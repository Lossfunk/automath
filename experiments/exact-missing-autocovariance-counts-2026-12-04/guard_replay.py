"""An opt-in cost guard with an exact fallback, plus isolated RSS checks."""
import json,resource,statistics,sys,time
import numpy as np
from replay import native,K,c_uint64,direct
from short_replay import acov

K.limited_run_counts.argtypes=[*K.run_counts.argtypes,c_uint64]
K.limited_run_counts.restype=c_uint64
def guarded(v,L):
    v=np.ascontiguousarray(v,dtype=np.uint8)
    n=len(v)
    d=np.empty(L+1,np.int64)
    p=K.limited_run_counts(v.ctypes.data,n,L,d.ctypes.data,2*n)
    if p!=(1<<64)-1:
        return d,"runs",p
    if ((n+63)//64)*(L+1)<=100_000_000:
        return native(v,L,"packed")[0],"packed",None
    return direct(v)[:L+1],"stock-counts",None

if __name__=="__main__":
    if len(sys.argv)>1:
        x=np.load("power.npy")
        t=time.perf_counter()
        res,d,p=acov(x,1440,sys.argv[1])
        sec=time.perf_counter()-t
        print(json.dumps(dict(mode=sys.argv[1],sec=sec,peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)))
    else:
        runs={}
        for name in ("power-full","air-Aotizhongxin","air-Dingling","air-Wanshouxigong","fragmented"):
            if name.startswith("power") or name=="fragmented":
                x=np.load("power.npy")
                if name=="fragmented":
                    x=x[:32768].copy();x[::2]=np.nan
            else: x=np.load(name+".npy")
            v=~np.isnan(x);L=len(v)-1;t=[]
            ref=native(v,L,"packed" if name=="fragmented" else "runs")[0]
            for _ in range(5):
                s=time.perf_counter()
                d,m,p=guarded(v,L)
                t.append(time.perf_counter()-s)
                assert np.array_equal(d,ref)
            assert m==("packed" if name=="fragmented" else "runs")
            runs[name]=dict(mode=m,seconds=statistics.median(t),p=p)
        print(json.dumps(runs,indent=2))
