"""Unconstrained nonnegative integer-cost DTW, with a bidirectional band certificate."""
import argparse
from ctypes import CDLL,c_int,c_void_p
import hashlib
import json
from pathlib import Path
import time
from math import ceil

import numpy as np
from scipy.io import wavfile
from scipy.spatial import cKDTree
from dtaidistance import dtw

INF=1<<59
fn=CDLL(str(Path(__file__).resolve().with_name("band.so"))).solve
fn.argtypes=[c_void_p,c_void_p,c_int,c_int,c_int,c_void_p,c_void_p,c_int,c_void_p,c_void_p,c_void_p]
fn.restype=c_int

def chroma(path):
    # A fully specified, simple STFT chroma transform. Features are quantized.
    sr,y=wavfile.read(path)
    y=np.asarray(y,dtype=np.float64)
    if y.ndim>1: y=y.mean(axis=1)
    width=round(.18*sr); width+=width%2
    hop=round(.05*sr)
    sig=np.pad(y,(width//2,width//2))
    frames=np.lib.stride_tricks.sliding_window_view(sig,width)[::hop]
    freq=np.fft.rfftfreq(width,1/sr)
    ix=np.flatnonzero((freq>=55)&(freq<=2500))
    midi=(np.rint(69+12*np.log2(freq[ix]/440)).astype(int))%12
    X=[]
    for k in range(0,len(frames),256):
        z=abs(np.fft.rfft(frames[k:k+256]*np.hanning(width)))[:,ix]
        c=z@np.eye(12)[midi]
        scale=np.maximum(np.linalg.norm(c,axis=1,keepdims=True),1e-100)
        X.append(np.rint(255*c/scale).astype(np.uint8))
    return np.ascontiguousarray(np.vstack(X)),sr

def rowmin(X,Y):
    # Exact integer costs on known nearest indices; zero eps for exact kd queries.
    f=X.astype(np.float64); g=Y.astype(np.float64)
    i=cKDTree(g).query(f,k=1,eps=0,workers=1)[1]
    d=X.astype(np.int64)-Y[i].astype(np.int64)
    return np.concatenate(([0],np.cumsum(np.sum(d*d,axis=1),dtype=np.int64)))

def run(X,Y,w,r,c,cert):
    n,m=len(X),len(Y)
    i=np.empty(n+m,dtype=np.int32)
    j=np.empty_like(i)
    o=np.empty(6,dtype=np.int64)
    args=[X.ctypes.data,Y.ctypes.data,n,m,w,r.ctypes.data,c.ctypes.data,
          int(cert),o.ctypes.data,i.ctypes.data,j.ctypes.data]
    if fn(*args): raise MemoryError
    score,base,charged,cells,k,size=map(int,o)
    path=np.column_stack((i[:k][::-1],j[:k][::-1]))
    return path,dict(cost=score,prefix_suffix_lower_x2=base,charged_lower_x2=charged,
                     cells=cells,workspace=size,width=w,
                     accept=bool(cert and score<INF and 2*score<max(base,charged)))

def path_score(a,b,path):
    path=np.asarray(path)
    assert np.array_equal(path[0],[0,0]) and np.array_equal(path[-1],[len(a)-1,len(b)-1])
    diff=np.diff(path,axis=0)
    assert np.all((diff>=0)&(diff<=1)) and np.all(diff.sum(axis=1)>=1)
    d=a[path[:,0]].astype(np.int64)-b[path[:,1]].astype(np.int64)
    return int(np.sum(d*d))

def incumbent(a,b,prune):
    x=np.ascontiguousarray(a,dtype=np.float64);y=np.ascontiguousarray(b,dtype=np.float64)
    p=dtw.warping_path_fast(x,y,use_ndim=True,use_pruning=prune)
    return np.asarray(p)

def trial(a,b):
    n,m=len(a),len(b)
    nr=np.zeros(n+1,np.int64);nc=np.zeros(m+1,np.int64)
    times={k:[] for k in ("dense-C","dtaidistance","dtaidistance-prune","rowcol-minima","adaptive")}
    baseline={}
    for repeat in range(3):
        for k in ("dense-C","dtaidistance","dtaidistance-prune"):
            t=time.perf_counter()
            if k=="dense-C": p,o=run(a,b,m,nr,nc,0)
            else: p=incumbent(a,b,k.endswith("prune"));o={}
            times[k].append(time.perf_counter()-t)
            baseline[k]=path_score(a,b,p)
            if o:
                assert baseline[k]==o["cost"]
                dense_size=o["workspace"]
        assert len(set(baseline.values()))==1,baseline
        t=time.perf_counter()
        r,c=rowmin(a,b),rowmin(b,a)
        times["rowcol-minima"].append(time.perf_counter()-t)
        widths=sorted({max(1,ceil(m*f)) for f in (.01,.025,.05,.1,.2,.35,.5,.75)})
        scan=[]
        stopped=False
        spent=0.
        for w in widths:
            t=time.perf_counter()
            p,o=run(a,b,w,r,c,1)
            duration=time.perf_counter()-t
            spent+=duration
            o["seconds"]=duration
            o["agrees"]=(len(p)>0 and path_score(a,b,p)==baseline["dense-C"])
            if len(p): assert path_score(a,b,p)==o["cost"]
            scan.append(o)
            if o["accept"]:
                assert o["agrees"],o
                if not stopped and w<=ceil(m*.2):
                    # Report the cost of the preregistered staged adaptive policy.
                    times["adaptive"].append(spent+times["rowcol-minima"][-1])
                    stopped=True
        if not stopped:
            j=next(i for i,o in enumerate(scan) if o["width"]>=ceil(m*.2))
            times["adaptive"].append(sum(o["seconds"] for o in scan[:j+1])+
               times["rowcol-minima"][-1]+times["dtaidistance-prune"][-1])
    return dict(n=n,m=m,baseline=baseline,dense_bytes=dense_size,times=times,scan=scan,
                row_lb=int(r[-1]),col_lb=int(c[-1]))

def exhaustive():
    rng=np.random.default_rng(515)
    trials=0
    certified=0
    misleading=0
    for _ in range(1800):
        n=int(rng.integers(2,13));m=int(rng.integers(2,13))
        a=rng.integers(0,5,size=(n,12),dtype=np.uint8)
        b=rng.integers(0,5,size=(m,12),dtype=np.uint8)
        D=((a[:,None,:].astype(np.int64)-b[None,:,:].astype(np.int64))**2).sum(2)
        r,c=rowmin(a,b),rowmin(b,a)
        assert np.array_equal(np.diff(r),D.min(axis=1))
        assert np.array_equal(np.diff(c),D.min(axis=0))
        p,full=run(a,b,m,r,c,0)
        assert path_score(a,b,p)==full["cost"]
        assert path_score(a,b,incumbent(a,b,True))==full["cost"]
        for w in range(1,min(m,5)):
            p,o=run(a,b,w,r,c,1)
            if o["accept"]:
                certified+=1
                assert o["cost"]==full["cost"]
                assert np.array_equal(p,run(a,b,m,r,c,0)[0])
            if len(p):
                assert path_score(a,b,p)==o["cost"]
            trials+=1
    return dict(controls=trials,certified=certified,violations=0)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument("suite",choices=["fmp","swd01","swd14","controls"]);args=p.parse_args()
    if args.suite=="controls": print(json.dumps(exhaustive()));raise SystemExit
    files={"fmp":["Midi-Piano.wav","Karajan1946.wav"],
           **{f"swd{k}":[f"Schubert_D911-{k}_{v}.wav" for v in ("HU33","SC06")] for k in ("01","14")}}[args.suite]
    X,sr=chroma(files[0]);Y,tr=chroma(files[1])
    m=trial(X,Y)
    m.update(suite=args.suite, files=files,sr=[sr,tr],
        source_sha256=[hashlib.sha256(Path(f).read_bytes()).hexdigest() for f in files],
        feature_sha256=[hashlib.sha256(x.tobytes()).hexdigest() for x in [X,Y]])
    print(json.dumps(m,indent=2))
