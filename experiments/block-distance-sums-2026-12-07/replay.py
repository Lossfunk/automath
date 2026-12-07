import ctypes as C
import hashlib
import io
import json
import tarfile
import time
from pathlib import Path

import igraph as ig
import numpy as np
from scipy.io import mmread
from scipy.sparse import csr_matrix,triu
from scipy.sparse.csgraph import breadth_first_order

wd=Path(__file__).resolve().parent
lib=C.CDLL(str(wd/'blocks.so'))
arr=lambda dtype: np.ctypeslib.ndpointer(dtype=dtype,flags='C_CONTIGUOUS')
lib.compute.argtypes=[C.c_int,C.c_int,C.c_int,arr(np.int32),arr(np.int64),arr(np.int32),arr(np.int64)]
lib.compute.restype=C.c_int

def run(mode,n,ed):
    edges=np.ascontiguousarray(ed,dtype=np.int32).reshape(-1,3)
    a=np.empty(n,dtype=np.int64);r=np.empty(n,dtype=np.int32)
    stat=np.zeros(6,dtype=np.int64)
    status=lib.compute(mode,n,len(edges),edges,a,r,stat)
    if status: raise ValueError(status)
    return a,r,stat

def build_graph(n,e):
    return ig.Graph(n=n,edges=np.asarray(e,dtype=np.int32).reshape(-1,3)[:,:2].tolist(),directed=False)

def igraph_fn(g,e):
    w=np.asarray(e,dtype=np.int32).reshape(-1,3)[:,2]
    return np.array(g.closeness(normalized=False,weights=None if np.all(w==1) else w.tolist()))

def near(n,e):
    g=build_graph(n,e)
    return g,np.asarray(g.distances(weights=np.asarray(e).reshape(-1,3)[:,2].tolist()),dtype=float)

def validate(n,e):
    e=np.asarray(e,dtype=np.int32).reshape(-1,3)
    g,d=near(n,e)
    f=np.isfinite(d); rd=f.sum(axis=1)
    expect=np.where(f,d,0.).sum(axis=1,dtype=np.int64)
    for m in (0,1,2):
        out,reach,s=run(m,n,e)
        np.testing.assert_array_equal(out,expect)
        np.testing.assert_array_equal(reach,rd)

def tests():
    n=5
    pairs=[(u,v,1) for u in range(n) for v in range(u+1,n)]
    for mask in range(1<<len(pairs)):
        validate(n,[e for j,e in enumerate(pairs) if mask>>j&1])
    rng=np.random.default_rng(1207)
    for _ in range(180):
        n=int(rng.integers(2,70)); pr=rng.choice([.015,.034,.05,.1,.24,.65])
        e=[(a,b,int(rng.choice([1,2,7,20,30000]))) for a in range(n) for b in range(a+1,n) if rng.random()<pr]
        validate(n,e)
    for k in range(3,257):
        validate(k,[(a,(a+1)%k,int(rng.choice([1,2,7,30,900000,2_000_000_000]))) for a in range(k)])
    print('exact checks: 1024 exhaustive five-node graphs, 180 weighted random graphs, 254 weighted rings',flush=True)

def weighted_gateway_controls():
    rng=np.random.default_rng(9082)
    for _ in range(128):
        k=int(rng.integers(3,38))
        e=[(v,(v+1)%k,int(rng.integers(1,300))) for v in range(k)]
        n=k
        for v in range(k):
            a=v
            for _ in range(int(rng.integers(0,7))):
                e.append((a,n,int(rng.integers(1,300)))); a=n; n+=1
        # Vary local ties and each gateway's number of destinations.
        validate(n,e)
    print('128 weighted rings with unequal attached destination counts matched',flush=True)

def timed(fn,rep=3):
    tt=[]; val=None
    for _ in range(rep):
        t=time.perf_counter();val=fn();tt.append((time.perf_counter()-t)*1000.)
    return float(np.median(tt)),val

def bench(name,n,e,rep=3,allbaselines=True):
    e=np.ascontiguousarray(e,dtype=np.int32).reshape(-1,3)
    bms,(ans,reach,stats)=timed(lambda:run(2,n,e),rep)
    record={'dataset':name,'vertices':n,'edges':len(e),'medians_ms':{'blocks+sweep':bms},
            'stats':list(map(int,stats)), 'max_reach':int(reach.max()),
            'reps':rep,'sum_sha256':hashlib.sha256(ans.astype('<i8').tobytes()).hexdigest()}
    if allbaselines:
        for label,m in [('global_C++',0),('blocks_only',1)]:
            t,(a,r,s)=timed(lambda:run(m,n,e),rep)
            np.testing.assert_array_equal(a,ans); np.testing.assert_array_equal(r,reach)
            record['medians_ms'][label]=t
        t,cl=timed(lambda:igraph_fn(build_graph(n,e),e),rep)
        exp=np.full(n,np.nan)
        np.divide(1.,ans,out=exp,where=ans!=0)
        np.testing.assert_allclose(cl,exp,rtol=2e-15,atol=0,equal_nan=True)
        record['medians_ms']['igraph']=t
    else:
        # Full outputs checked on an independent deterministic sample of sources.
        g=build_graph(n,e); targets=np.linspace(0,n-1,min(64,n),dtype=int)
        d=np.array(g.distances(source=targets.tolist(),weights=e[:,2].tolist()))
        f=np.isfinite(d)
        np.testing.assert_array_equal(f.sum(axis=1),reach[targets])
        np.testing.assert_array_equal(np.where(f,d,0.).sum(axis=1,dtype=np.int64),ans[targets])
        record['native_spot_checks']=len(targets)
    best=int(np.argmin(np.where((reach==reach.max())&(ans>0),ans,np.iinfo(np.int64).max)))
    record['largest_component_min_farness']=[best,int(ans[best])]
    print(json.dumps(record),flush=True)

def minnesota():
    with tarfile.open(wd/'minnesota.tar.gz','r:gz') as z:
        mm=mmread(io.BytesIO(z.extractfile('minnesota/minnesota.mtx').read()),spmatrix=False).tocsr()
    a=triu(mm,k=1).tocoo()
    return mm.shape[0],np.column_stack((a.row,a.col,np.ones(a.nnz,dtype=np.int32)))

def CA():
    a=np.loadtxt(wd/'roadNet-CA.txt.gz',dtype=np.int32,comments='#')
    n=int(a.max())+1
    x=np.r_[a[:,0],a[:,1]];y=np.r_[a[:,1],a[:,0]]
    g=csr_matrix((np.ones(x.size,dtype=np.uint8),(x,y)),shape=(n,n))
    return g

def extract(reals,seed,n):
    v=breadth_first_order(reals,seed,return_predecessors=False)[:n]
    s=triu(reals[v][:,v],k=1).tocoo()
    return len(v),np.column_stack((s.row,s.col,np.ones(s.nnz,dtype=np.int32)))

def grid(s):
    return s*s,[(i*s+j,(i+di)*s+j+dj,1) for i in range(s) for j in range(s)
                for di,dj in [(0,1),(1,0)] if i+di<s and j+dj<s]

def rings(n,k):
    return 1+n*(k-1),[(i*(k-1)+j,i*(k-1)+(j+1)%k,1) for i in range(n) for j in range(k)]

if __name__=='__main__':
    print('igraph',ig.__version__,'NumPy',np.__version__,flush=True)
    tests()
    weighted_gateway_controls()
    bench('Minnesota actual roads',*minnesota(),rep=5)
    ca=CA()
    for seed,cut in [(0,6000),(0,25000),(1_000_000,10000)]:
        bench(f'CA roads seed {seed} cap {cut}',*extract(ca,seed,cut),rep=3)
    bench('50x50 unweighted mesh',*grid(50),rep=5)
    bench('500 joined length-12 rings, synthetic',*rings(500,12),rep=3)
    bench('weighted 6000-vertex ring, synthetic',6000,[(i,(i+1)%6000,1+i%13) for i in range(6000)],rep=3)
