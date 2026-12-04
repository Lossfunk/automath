"""Exact cell pruning with a feasible narrow-band path as the upper bound."""
from ctypes import CDLL,c_int,c_int64,c_void_p
from pathlib import Path
from math import ceil
import argparse
import json
import time
import numpy as np
from replay import INF,run,chroma,path_score,incumbent,rowmin,dtw

prune=CDLL(str(Path(__file__).resolve().with_name("band.so"))).prune
prune.argtypes=[c_void_p,c_void_p,c_int,c_int,c_int64,c_void_p,c_void_p,c_void_p,c_void_p,c_void_p,c_int]
prune.restype=c_int

seed=CDLL(str(Path(__file__).resolve().with_name("band.so"))).seed
seed.argtypes=[c_void_p,c_void_p,c_int,c_int,c_int]
seed.restype=c_int64

def upper_bound(a,b,w):
    return int(seed(a.ctypes.data,b.ctypes.data,len(a),len(b),w))

def execute(a,b,upper,r,c,packed=True):
    n,m=len(a),len(b)
    i=np.empty(n+m,dtype=np.int32)
    j=np.empty_like(i)
    o=np.zeros(5,dtype=np.int64)
    status=prune(a.ctypes.data,b.ctypes.data,n,m,upper,r.ctypes.data,c.ctypes.data,
                 o.ctypes.data,i.ctypes.data,j.ctypes.data,int(packed))
    if status: raise MemoryError
    score,cells,trace,k,allocated=map(int,o)
    return np.column_stack((i[:k][::-1],j[:k][::-1])),dict(
        score=score,cells=cells,trace_bytes=trace,trace_capacity=allocated)

def filepair(case):
    if case=="fmp": return ["Midi-Piano.wav","Karajan1946.wav"]
    k=case[-2:]
    return [f"Schubert_D911-{k}_{v}.wav" for v in ("HU33","SC06")]

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument("case",choices=["fmp","swd01","swd14","controls"])
    p.add_argument("--width",type=float,default=.05)
    a0=p.parse_args()
    if a0.case=="controls":
        rng=np.random.default_rng(881)
        for cnt in range(1200):
            n,m=map(int,rng.integers(1,16,2))
            a=rng.integers(0,5,(n,12),dtype=np.uint8)
            b=rng.integers(0,5,(m,12),dtype=np.uint8)
            r,c=rowmin(a,b),rowmin(b,a)
            p,info=run(a,b,m,r,c,False)
            for w in range(min(m,5)):
                assert upper_bound(a,b,w)==run(a,b,w,r,c,False)[1]["cost"]
            for val in (info["cost"],info["cost"]+10,info["cost"]+100):
                q,o=execute(a,b,val,r,c)
                qn,on=execute(a,b,val,r,c,False)
                assert np.array_equal(p,q) and o["score"]==info["cost"]
                assert np.array_equal(q,qn) and o["score"]==on["score"]
        print(json.dumps(dict(checks=3600,violations=0)))
        raise SystemExit
    a,b=[chroma(f)[0] for f in filepair(a0.case)]
    n,m=len(a),len(b)
    zc=np.zeros(m+1,np.int64);zr=np.zeros(n+1,np.int64)
    r,c=rowmin(a,b),rowmin(b,a)
    reference=incumbent(a,b,False)
    truth=path_score(a,b,reference)
    cycles=["dense-C","dtaidistance","dtaidistance-prune","byte-trace","packed","packed-potentials","dtaidistance-same-upper"]
    out={k:[] for k in cycles}
    for rep in range(5):
        for mode in cycles[rep:]+cycles[:rep]:
            t=time.perf_counter()
            info={}
            if mode=="dense-C":
                path,info=run(a,b,m,zr,zc,False)
            elif mode in ("dtaidistance","dtaidistance-prune"):
                path=incumbent(a,b,mode.endswith("prune"))
            else:
                w=max(1,ceil(m*a0.width))
                U=upper_bound(a,b,w)
                if U>=INF: raise ValueError("No path within upper-bound band")
                if mode=="dtaidistance-same-upper":
                    p=dtw.warping_path_fast(a.astype(np.float64),b.astype(np.float64),
                        use_ndim=True,max_dist=np.nextafter(np.sqrt(U),np.inf),use_pruning=False)
                    path=np.asarray(p)
                else:
                    if mode=="packed-potentials": rr,cc=rowmin(a,b),rowmin(b,a)
                    else:rr,cc=zr,zc
                    path,info=execute(a,b,U,rr,cc,mode!="byte-trace")
                info.update(upper=U,upper_width=w)
            duration=time.perf_counter()-t
            assert path_score(a,b,path)==truth,(mode,truth,path_score(a,b,path))
            out[mode].append(dict(seconds=duration,**info))
    print(json.dumps(dict(n=n,m=m,case=a0.case,truth=truth,w_fraction=a0.width,out=out),indent=2))
