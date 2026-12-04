"""Separate-process maximum resident memory on an already loaded feature pair."""
from replay import chroma,dtw,path_score
from prune_replay import execute,upper_bound
from pathlib import Path
import resource
import time
import numpy as np
import sys
import json
from math import ceil

if sys.argv[1]=="prepare":
    for k in ("01","14"):
        a,b=[chroma(f"Schubert_D911-{k}_{v}.wav")[0] for v in ("HU33","SC06")]
        np.savez(f"features-{k}.npz",a=a,b=b)
    raise SystemExit
mode=sys.argv[1]
k=sys.argv[2]
data=np.load(f"features-{k}.npz")
A,B=data["a"],data["b"]
n,m=len(A),len(B)
base=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
start=time.perf_counter()
if mode=="packed":
    U=upper_bound(A,B,ceil(.05*m))
    path,info=execute(A,B,U,np.zeros(n+1,np.int64),np.zeros(m+1,np.int64))
else:
    path=dtw.warping_path_fast(A.astype(np.float64),B.astype(np.float64),use_ndim=True,
        use_pruning=mode=="stock-prune",use_lowmem=mode=="stock-lowmem")
sec=time.perf_counter()-start
peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
print(json.dumps(dict(suite=k,mode=mode,seconds=sec,base_kib=base,peak_kib=peak,score=path_score(A,B,path))))
