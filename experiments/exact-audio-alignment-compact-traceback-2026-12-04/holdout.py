"""Frozen two-song tuning and independent song-level holdout for exact DTW."""
from pathlib import Path
import csv
from collections import Counter
import json
from math import ceil
import os
import resource
import statistics
import subprocess
import sys
import time
import numpy as np
from replay import chroma, dtw, path_score, INF
from prune_replay import execute, upper_bound

DEV=("01","14")
HOLDOUT=tuple(f"{i:02}" for i in range(1,25) if f"{i:02}" not in DEV)
CAP_KIB=96*1024
GRID=("default","128","512","1024","1536","2048")
REPEATS=3

def annotations(k,version):
    p=Path(f"Schubert_D911-{k}_{version}.csv")
    counts=Counter()
    data={}
    with p.open(encoding="utf-8-sig",newline="") as f:
        rows=csv.DictReader(f, delimiter=";")
        for row in rows:
            row={key.strip().lower():value for key,value in row.items()}
            label=row["measure"].strip()
            if not label.isdecimal() or int(label)<1:
                continue
            counts[label]+=1
            data[label,counts[label]]=float(row["start"])
    return data

def prepare(songs):
    for k in songs:
        p=Path(f"features-{k}.npz")
        if not p.exists():
            t=time.perf_counter()
            (a,sa),(b,sb)=[chroma(f"Schubert_D911-{k}_{v}.wav") for v in ("HU33","SC06")]
            np.savez(p,a=a,b=b,hopA=round(.05*sa)/sa,hopB=round(.05*sb)/sb,feature_seconds=time.perf_counter()-t)

def transfer(path, xy, inlen, inhop, outhop, points):
    p,q=path[:,xy],path[:,1-xy]
    mi=np.full(inlen,np.inf); ma=np.full(inlen,-np.inf)
    np.minimum.at(mi,p,q); np.maximum.at(ma,p,q)
    assert np.all(np.isfinite(mi)) and np.all(np.isfinite(ma))
    return np.interp(points/inhop,np.arange(inlen),(mi+ma)*.5*outhop)

def child(k,mode,path_out,keyshift="0"):
    with np.load(f"features-{k}.npz") as d: a,b=d["a"],d["b"]
    if int(keyshift): b=np.ascontiguousarray(np.roll(b,int(keyshift),axis=1))
    n,m=a.shape[0],b.shape[0]
    major0=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    t=time.perf_counter()
    if mode.startswith("packed"):
        U=upper_bound(a,b,ceil(.05*m)) if mode=="packed" else INF
        path,stats=execute(a,b,U,np.zeros(n+1,np.int64),np.zeros(m+1,np.int64))
    else:
        setting=False if mode=="dense" else True if mode=="default" else int(mode)
        path=np.asarray(dtw.warping_path_fast(a.astype(np.float64),b.astype(np.float64),
            use_ndim=True,use_lowmem=setting,use_pruning=False))
        stats={}
    elapsed=time.perf_counter()-t
    major=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    cost=path_score(a,b,path)
    if stats: assert cost==stats["score"]
    np.save(path_out,path)
    return dict(k=k,mode=mode,seconds=elapsed,rss_kib=major,base_kib=major0,n=n,m=m,
                score=cost,**{x:y for x,y in stats.items() if x!="score"})

def assess(k, modes, with_anchors, keyshift=0):
    rows=[]; paths={}
    for rep in range(REPEATS):
        for mode in modes[rep%len(modes):]+modes[:rep%len(modes)]:
            out=f"runpath-{mode}.npy"
            run=subprocess.run([sys.executable,__file__,"child",k,mode,out,str(keyshift)],
                check=True,text=True,capture_output=True)
            d=json.loads(run.stdout)
            rows.append(d)
            p=np.load(out)
            if mode in paths: assert np.array_equal(p,paths[mode]),(k,mode)
            paths[mode]=p
    assert len({d["score"] for d in rows})==1,(k,rows)
    assert np.array_equal(paths["packed"],paths["packed-no-prune"]),k
    result=dict(timings=rows,stock_identical_path={mode:bool(np.array_equal(path,paths["packed"])) for mode,path in paths.items()})
    if with_anchors:
        with np.load(f"features-{k}.npz") as d:
            hops=[float(d["hopA"]),float(d["hopB"])]
            lengths=[len(d["a"]),len(d["b"])]
            result["feature_seconds"]=float(d["feature_seconds"])
        assert all(abs(h-.05)<.0001 for h in hops)
        a,b=[annotations(k,v) for v in ["HU33","SC06"]]
        ca=Counter(mk[0] for mk in a); cb=Counter(mk[0] for mk in b)
        shared=[mk for mk in a if mk in b and ca[mk[0]]==cb[mk[0]]]
        ids=[mk for mk in shared if all(0<=p[mk]<=(n-1)*h for p,n,h in zip((a,b),lengths,hops))]
        assert ids,(k,a,b)
        result["anchor_counts"]=[len(a),len(b),len(shared),len(ids)]
        result["anchor_ids"]=ids
        times=[np.asarray([p[mk] for mk in ids]) for p in (a,b)]
        if any(np.any(np.diff(x)<0) for x in times):
            raise ValueError((k,"matched measure ids are not chronological"))
        result["anchor_times"]= [x.tolist() for x in times]
        result["predictions"]={mode:[transfer(p,i,lengths[i],hops[i],hops[1-i],times[i]).tolist()
                                      for i in range(2)] for mode,p in paths.items()}
    return result

if __name__=="__main__":
    job,*args=sys.argv[1:]
    if job=="child":
        print(json.dumps(child(*args)))
    if job=="prepare":
        prepare(args)
    if job=="tune":
        data={k:assess(k,("packed","packed-no-prune","dense")+GRID,False) for k in DEV}
        elig=[]
        for mode in GRID:
            rows=[[d for d in data[k]["timings"] if d["mode"]==mode] for k in DEV]
            if max(r["rss_kib"] for group in rows for r in group)<=CAP_KIB:
                elig.append((sum(statistics.median(r["seconds"] for r in group) for group in rows),mode))
        assert elig
        locked=min(elig)[1]
        Path("tuning.json").write_text(json.dumps(dict(locked=locked,eligible=sorted(elig),cap_kib=CAP_KIB,dev=data),indent=2)+"\n")
        print("Locked setting",locked,flush=True)
    if job=="keyaudit":
        REPEATS=1  # Secondary quality check, not a timing comparison.
        locked=json.loads(Path("tuning.json").read_text())["locked"]
        def pitch(key):
            letter=key.split(":")[0]
            pc={"C":0,"D":2,"E":4,"F":5,"G":7,"A":9,"B":11}[letter[0]]
            return pc+letter[1:].count("#")-letter[1:].count("b")
        with open("ann_audio_globalkey.csv",newline="") as f:
            keys={(r["WorkID"][-2:],r["PerformanceID"]):r["key"] for r in csv.DictReader(f,delimiter=";")}
        for k in args or HOLDOUT:
            shift=(pitch(keys[k,"HU33"])-pitch(keys[k,"SC06"])+6)%12-6
            if shift:
                # Include the independent dense recurrence in this check.
                out=assess(k,("packed","packed-no-prune","dense",locked),True,shift)
                out["keyshift"]=shift
            else:
                out=json.loads(Path(f"song-{k}.json").read_text())
                out["keyshift"]=0
            Path(f"key-song-{k}.json").write_text(json.dumps(out,separators=(",",":"))+"\n")
            print(k,shift,out["stock_identical_path"],flush=True)
    if job=="audit":
        locked=json.loads(Path("tuning.json").read_text())["locked"]
        for k in args or HOLDOUT:
            out=assess(k,tuple(dict.fromkeys(("packed","packed-no-prune","dense","default",locked))),True)
            Path(f"song-{k}.json").write_text(json.dumps(out,separators=(",",":"))+"\n")
            print(k,out["anchor_counts"],out["stock_identical_path"],flush=True)
