"""Secondary warm-file replay: audio read, chroma computation, path and timing map."""
import csv
import json
from math import ceil
import resource
import subprocess
import sys
import time
import numpy as np
from holdout import HOLDOUT, annotations, transfer
from replay import chroma, dtw, path_score
from prune_replay import execute, upper_bound

def key_shift(k):
    def pc(key):
        t=key.split(":")[0]
        return {"C":0,"D":2,"E":4,"F":5,"G":7,"A":9,"B":11}[t[0]]+t[1:].count("#")-t[1:].count("b")
    with open("ann_audio_globalkey.csv",newline="") as f:
        data={r["PerformanceID"]:pc(r["key"]) for r in csv.DictReader(f,delimiter=";") if r["WorkID"][-2:]==k}
    return (data["HU33"]-data["SC06"]+6)%12-6

def shot(k,mode,normalize="0"):
    start=time.perf_counter()
    (a,sa),(b,sb)=[chroma(f"Schubert_D911-{k}_{v}.wav") for v in ("HU33","SC06")]
    if normalize=="1":
        b=np.ascontiguousarray(np.roll(b,key_shift(k),axis=1))
    pre=time.perf_counter()
    if mode=="packed":
        U=upper_bound(a,b,ceil(.05*len(b)))
        p,_=execute(a,b,U,np.zeros(len(a)+1,np.int64),np.zeros(len(b)+1,np.int64))
    else:
        p=np.asarray(dtw.warping_path_fast(a.astype(np.float64),b.astype(np.float64),
             use_ndim=True,use_lowmem=True if mode=="default" else int(mode),use_pruning=False))
    n,m=len(a),len(b)
    h,g=round(.05*sa)/sa,round(.05*sb)/sb
    mapped=[]
    for i,version,lin,hin,hout in ((0,"HU33",n,h,g),(1,"SC06",m,g,h)):
        pts=np.asarray([t for t in annotations(k,version).values() if 0<=t<=(lin-1)*hin])
        mapped.extend(transfer(p,i,lin,hin,hout,pts).tolist())
    end=time.perf_counter()
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(json.dumps(dict(song=k,mode=mode,seconds=end-start,feature_seconds=pre-start,
                          rss_kib=peak,n=n,m=m,cost=path_score(a,b,p),n_mapped=len(mapped))))

if __name__=="__main__":
    if len(sys.argv)>1 and sys.argv[1]!="--normalize":
        shot(*sys.argv[1:])
    else:
        setting=json.load(open("tuning.json"))["locked"]
        normalize="1" if "--normalize" in sys.argv else "0"
        for j,k in enumerate(HOLDOUT):
            order=("packed",setting) if j%2 else (setting,"packed")
            rows=[json.loads(subprocess.check_output([sys.executable,__file__,k,m,normalize],text=True)) for m in order]
            assert rows[0]["cost"]==rows[1]["cost"] and rows[0]["n_mapped"]==rows[1]["n_mapped"]
            print(json.dumps(rows),flush=True)
