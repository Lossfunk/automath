"""Check deterministic path identity and separate sparse pruning from 2-bit trace packing."""
import json
from math import ceil
import time
import numpy as np
from replay import run,chroma,INF,path_score
from prune_replay import execute,upper_bound,filepair

res={}
for name in ("fmp","swd01","swd14"):
    a,b=[chroma(f)[0] for f in filepair(name)]
    n,m=len(a),len(b);r=np.zeros(n+1,np.int64);c=np.zeros(m+1,np.int64)
    p,d=run(a,b,m,r,c,False)
    U=upper_bound(a,b,ceil(.05*m))
    steps={"dense-packing":[],"pruned-packing":[]}
    for i in range(7):
        order=list(steps)
        if i%2: order.reverse()
        for k in order:
            t=time.perf_counter()
            cap=U if k=="pruned-packing" else INF-1
            if k=="pruned-packing":
                assert upper_bound(a,b,ceil(.05*m))==U
            q,o=execute(a,b,cap,r,c,True)
            elapsed=time.perf_counter()-t
            assert np.array_equal(p,q)
            assert path_score(a,b,q)==d["cost"]
            steps[k].append(dict(seconds=elapsed,**o))
    res[name]=dict(dense=d,upper=U,steps=steps)
print(json.dumps(res,indent=2))
