import collections
import csv
import ctypes as c
import hashlib
import io
import json
from pathlib import Path
import time
import zipfile
import numpy as np
import duckdb
import moocore
import optuna
from optuna.study._multi_objective import _fast_non_domination_rank

d=Path(__file__).resolve().parent
lib=c.CDLL(str(d/'rank.so'))
vec=lambda dtype: np.ctypeslib.ndpointer(dtype=dtype,flags='C_CONTIGUOUS')
lib.rank_points.argtypes=[vec(np.float64),c.c_int,c.c_int,vec(np.int32),c.c_int]
lib.rank_points.restype=c.c_int

def native(x,mode=0):
    x=np.ascontiguousarray(x,dtype=np.float64)
    if x.ndim!=2:raise ValueError(x.shape)
    r=np.empty(len(x),dtype=np.int32)
    status=lib.rank_points(x,*x.shape,r,mode)
    if status<0:raise ValueError(status)
    return r-1

def peel(x):
    """Independent simultaneous peeling from the full strict-predecessor relation."""
    if not len(x):return np.empty(0,dtype=int)
    dominates=np.all(x[:,None,:]<=x[None,:,:],axis=2)&np.any(x[:,None,:]<x[None,:,:],axis=2)
    r=np.full(len(x),-1,dtype=np.int32)
    indegree=dominates.sum(axis=0)
    k=0
    while (r<0).any():
        alive=(indegree==0)&(r<0)
        assert alive.any()
        r[alive]=k
        indegree-=dominates[alive].sum(axis=0)
        k+=1
    return r

def tests():
    rng=np.random.default_rng(9004)
    cube=np.array([(a,b,c) for a in range(2) for b in range(2) for c in range(2)], dtype=float)
    for mask in range(1<<len(cube)):
        x=cube[[bool(mask>>i&1) for i in range(len(cube))]]
        np.testing.assert_array_equal(native(x),peel(x))
    for i in range(450):
        n=int(rng.integers(1,300)); d=int(rng.choice([2,3]))
        x=rng.integers(-3,int(rng.choice([0,12,200])),size=(n,d)).astype(float)
        if i%5==0:x[x[:,0]==0,0]=-0.0
        pp=peel(x)
        np.testing.assert_array_equal(native(x),pp)
        np.testing.assert_array_equal(native(x,1),pp)
        np.testing.assert_array_equal(moocore.pareto_rank(x),pp)
        np.testing.assert_array_equal(_fast_non_domination_rank(x),pp)
    for value in (np.inf,np.nan,-np.inf):
        try:native([[2,value,1]])
        except ValueError:pass
        else:raise AssertionError(value)
    print('Independent peeling: 256 cube subsets and 450 seeded numeric fixtures; non-finite input guard checked.',flush=True)

def sampletime(f,loops):
    out=f();times=[]
    for _ in range(loops):
        t=time.perf_counter();out=f();times.append(1000*(time.perf_counter()-t))
    return float(np.median(times)),out

def bench(name,x,loops=5,try_optuna=True,try_quad=True):
    x=np.ascontiguousarray(x,dtype=np.float64)
    t,r=sampletime(lambda:native(x),loops)
    tm,s=sampletime(lambda:moocore.pareto_rank(x),loops)
    np.testing.assert_array_equal(r,s)
    times={'sweep':t,'moocore':tm}
    if try_optuna:
        to,oranks=sampletime(lambda:_fast_non_domination_rank(x),loops)
        times['optuna']=to
        np.testing.assert_array_equal(r,oranks)
    if try_quad:
        tq,qr=sampletime(lambda:native(x,1),loops)
        times['native_quadratic']=tq
        np.testing.assert_array_equal(r,qr)
    counts=np.bincount(r).astype(int)
    print(json.dumps({'name':name,'n':len(x),'d':x.shape[1],'distinct':len(np.unique(x,axis=0)),
      'fronts':len(counts),'first_front':int(counts[0]),'top_five':int(counts[:5].sum()),
      'ms':times,'digest':hashlib.sha256(r.astype('<i4').tobytes()).hexdigest()}),flush=True)
    return r

def epa():
    with zipfile.ZipFile(d/'vehicles.csv.zip') as z, io.TextIOWrapper(z.open('vehicles.csv')) as f:
        rows=[]
        for r in csv.DictReader(f):
            if int(r['year'])<2013 or r['fuelType'] not in ('Regular','Premium','Midgrade'):continue
            a,b,c=float(r['city08']),float(r['highway08']),float(r['co2TailpipeGpm'])
            if a>0 and b>0 and c>0:rows.append((-a,-b,c))
    return np.asarray(rows,dtype=np.float64)

def llm():
    conn=duckdb.connect(config={'threads':1})
    sql="""SELECT "#Params (B)", -IFEval, -"MMLU-PRO"
         FROM read_parquet(?) WHERE "#Params (B)">0 AND isfinite("#Params (B)")
         AND isfinite(IFEval) AND isfinite("MMLU-PRO") AND NOT coalesce(Flagged,false)"""
    return np.asarray(conn.execute(sql,[str(d/'leaderboard.parquet')]).fetchall(),dtype=np.float64)

def main():
    print('moocore',moocore.__version__,'Optuna',optuna.__version__,'NumPy',np.__version__,'DuckDB',duckdb.__version__,flush=True)
    tests()
    b=llm();a=epa()
    bench('Open LLM Leaderboard, 3 metrics',b)
    bench('EPA gasoline labels 2013+, 3 metrics',a)
    bench('Open LLM Leaderboard, 2 metrics',b[:,[0,2]])
    bench('EPA gasoline labels 2013+, 2 metrics',a[:,:2])
    g=np.random.default_rng(541)
    j=np.arange(3500,dtype=float)
    bench('one long chain (synthetic)',np.stack([j,j,j],axis=1),loops=3,try_optuna=False)
    j=np.arange(15000,dtype=float)
    bench('wide antichain (synthetic)',np.stack([j,-j,g.random(len(j))],axis=1),loops=3,try_quad=False)
    bench('heavy exact repeats (synthetic)',np.tile(np.array([[1.,2.,-5.],[3.,9.,6.],[0.,1.,7.]]),(10000,1)),loops=3,try_quad=False)
if __name__=='__main__':main()
