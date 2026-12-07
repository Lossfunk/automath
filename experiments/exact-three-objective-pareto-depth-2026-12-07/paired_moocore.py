from pathlib import Path
import ctypes as c
import csv
import io
import json
import time
import zipfile
import duckdb
import numpy as np
from replay import native, epa, llm, d as wd

vec=lambda dtype: np.ctypeslib.ndpointer(dtype=dtype,flags='C_CONTIGUOUS')
libs={}
for name in ('original','hybrid'):
    dll=c.CDLL(str(wd/('direct-'+name+'.so')))
    dll.f_rank.argtypes=[vec(np.int32),vec(np.float64),c.c_size_t,c.c_int]
    dll.f_rank.restype=None
    libs[name]=dll

def work(name,x):
    out=np.zeros(len(x),dtype=np.int32)
    libs[name].f_rank(out,x,len(x),x.shape[1])
    return out

def one(name,x,reps=9,report=True):
    x=np.ascontiguousarray(x,dtype=float); expected=native(x)
    row={n:[] for n in libs}
    for n in libs:np.testing.assert_array_equal(work(n,x),expected)
    for i in range(reps):
        ns=list(libs)
        if i%2:ns.reverse()
        for n in ns:
            t0=time.perf_counter(); r=work(n,x); row[n].append(1000*(time.perf_counter()-t0))
            np.testing.assert_array_equal(r,expected)
    residual=int(np.sum(expected>=16))
    if report:print(json.dumps(dict(name=name,n=len(x),d=x.shape[1],depth=int(expected.max())+1,
       residual_after_16=residual,guard=(x.shape[1]==3 and residual>=512 and len(x)-residual<=len(x)//4),
       ms={n:float(np.median(v)) for n,v in row.items()})),flush=True)

def oldepa():
    with zipfile.ZipFile(wd/'vehicles.csv.zip') as z,io.TextIOWrapper(z.open('vehicles.csv')) as f:
        out=[]
        for r in csv.DictReader(f):
            if int(r['year'])>=2013 or r['fuelType'] not in ('Regular','Premium','Midgrade'):continue
            x,y,z=float(r['city08']),float(r['highway08']),float(r['co2TailpipeGpm'])
            if x>0 and y>0 and z>0:out.append((-x,-y,z))
    return np.asarray(out,dtype=float)

def llm_b():
    con=duckdb.connect(config={'threads':1})
    return np.asarray(con.execute('''SELECT "#Params (B)", -BBH, -"MATH Lvl 5" FROM read_parquet(?)
           WHERE "#Params (B)">0 AND isfinite("#Params (B)") AND isfinite(BBH)
           AND isfinite("MATH Lvl 5") AND NOT coalesce(Flagged,false)
           ''',[str(wd/'leaderboard.parquet')]).fetchall(),dtype=float)

if __name__=='__main__':
    x=epa();y=llm()
    one('EPA 2013+ gasoline labels',x)
    one('Open LLM Leaderboard size/IFEval/MMLU-Pro',y)
    one('EPA pre-2013 gasoline labels, held out',oldepa())
    one('Open LLM Leaderboard size/BBH/MATH, held out metrics',llm_b())
    one('EPA, two objectives',x[:,:2])
    u=np.arange(15000,dtype=float)
    one('synthetic wide single front',np.c_[u,-u,2*u])
    v=np.arange(3500,dtype=float)
    one('synthetic one long chain',np.c_[v,v,v])
    one('synthetic exact repeats',np.tile(np.array([[1.,2.,-5.],[3.,9.,6.],[0.,1.,7.]]),(10000,1)))
    # Force heavy residuals including uneven front cardinalities, exact duplicates,
    # and arbitrary input order; compare the independently tested C++ algorithm.
    rng=np.random.default_rng(724)
    for i in range(180):
        n=int(rng.integers(512,2750)); a=rng.integers(0,10000,size=n)
        x=np.c_[a//5,a//7+rng.integers(-15,15,size=n),a//11+rng.integers(-10,10,size=n)]
        if i%3==0:x[1::6]=x[::6][:len(x[1::6])]
        one('deep random',x,reps=1,report=False)
    print('180 deep skew/repeat regression fixtures matched the standalone exact sorter.',flush=True)
