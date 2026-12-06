import os, sys, ctypes as ct, time, statistics as stat
import numpy as np
import duckdb as dd
import polars as pl
import pandas as pd

print(pl.__version__,dd.__version__,np.__version__,os.environ.get("POLARS_MAX_THREADS"),flush=True)
c=dd.connect(config={'threads':int(os.environ.get('POLARS_MAX_THREADS','4'))})
sql="""
select epoch(tpep_pickup_datetime)::BIGINT t,
round(100*trip_distance)::BIGINT x, round(100*fare_amount)::BIGINT y
from read_parquet($f)
where tpep_pickup_datetime >= '2025-01-01' and tpep_pickup_datetime < '2025-02-01'
and trip_distance between 0 and 100 and fare_amount between 0 and 1000
order by t,x,y
"""
path=os.path.abspath(sys.argv[1] if len(sys.argv)>1 else "yellow_tripdata_2025-01.parquet")
prep=[]
for _ in range(3):
    ts=time.perf_counter(); arr=c.execute(sql,{"f":path}).fetchnumpy(); prep.append(time.perf_counter()-ts)
print("common_parquet_filter_encode_sort_ms",round(1000*stat.median(prep),3),flush=True)
f=ct.CDLL('./rolling.so').rolling
i64=np.ctypeslib.ndpointer(dtype=np.int64,flags='C_CONTIGUOUS')
f.argtypes=(i64,i64,i64,ct.c_int64,ct.c_int64,np.ctypeslib.ndpointer(dtype=np.float64, flags='C_CONTIGUOUS')); f.restype=ct.c_int
print("all rows",len(arr['t']), "timestamp peers",len(arr['t'])-len(np.unique(arr['t'])),flush=True)
def test(k,w,reps=5):
    t,x,y=(np.ascontiguousarray(arr[p][:k]) for p in 'txy')
    n=len(t)
    z=pl.DataFrame(dict(t=t,x=x,y=y)).set_sorted('t')

    def cpp():
        a=np.empty(n)
        assert f(t,x,y,n,w,a)==1
        return a
    frame=f"{w-1} PRECEDING AND CURRENT ROW"
    def duck():
        return c.sql(f"select corr(x,y) over (order by t range between {frame}) c from dataset order by t").fetchnumpy()['c']
    series_x=pd.Series(x,index=pd.to_datetime(t,unit='s'),copy=False)
    series_y=pd.Series(y,index=series_x.index,copy=False)
    def pandas():
        a=series_x.rolling(f'{w}s',closed='right').corr(series_y).to_numpy()
        ends=np.flatnonzero(np.r_[t[:-1]!=t[1:],True])
        return np.repeat(a[ends],np.diff(np.r_[-1,ends]))
    def moment(e,name):
        return e.rolling_sum_by('t', f'{w}i').alias(name)
    def finish(m):
        m=m.cast(pl.Int128).with_columns(
          (pl.col('n')*pl.col('xx')-pl.col('x')*pl.col('x')).alias('vx'),
          (pl.col('n')*pl.col('yy')-pl.col('y')*pl.col('y')).alias('vy'),
          (pl.col('n')*pl.col('xy')-pl.col('x')*pl.col('y')).alias('cv'))
        # Avoid ** which may select a floating output in some versions.
        return m.select(pl.col('cv').cast(pl.Float64)/
            (pl.col('vx').cast(pl.Float64)*pl.col('vy').cast(pl.Float64)).sqrt()).to_series().to_numpy()
    exprs=[(pl.lit(1,dtype=pl.Int64).repeat_by(pl.len()).explode(),'n'),
        (pl.col('x'),'x'),(pl.col('y'),'y'),(pl.col('x')*pl.col('x'),'xx'),
        (pl.col('y')*pl.col('y'),'yy'),(pl.col('x')*pl.col('y'),'xy')]
    def polars_by():
        ms=z.with_columns(pl.lit(1,dtype=pl.Int64).alias('one'))
        return finish(ms.select(moment(e,name) for e,name in [(pl.col('one'),'n')]+exprs[1:]))
    def polars_group():
        return finish(z.with_columns([e.alias(k) for e,k in exprs[3:]]).rolling(index_column='t',period=f'{w}i').agg(
           [pl.len().alias('n')]+[pl.col(name).sum() for name in ('x','y','xx','yy','xy')]).drop('t'))
    def polars_stock():
        return z.rolling(index_column='t',period=f'{w}i').agg(pl.corr('x','y')).to_series(1).to_numpy()
    def run(tag,fn,target):
        aa=[]
        fn() # warm every method once
        for _ in range(reps):
            ts=time.perf_counter(); out=fn(); aa.append(time.perf_counter()-ts)
        out=np.ma.filled(out,np.nan)
        mask=np.isfinite(target)
        actual=np.isfinite(out)
        dm=np.count_nonzero(mask!=actual)
        mx=np.max(np.abs(out[mask&actual]-target[mask&actual]))
        if tag!="pandas_peers": assert dm==0 and mx<1e-8,(tag,dm,mx)
        print(tag,"ms",round(1e3*stat.median(aa),3),"undefined_mismatch",dm,"maxdiff",mx,flush=True)
    target=cpp()
    # Exact Python integer checks at random rows and at cutoff/tie boundaries.
    rng=np.random.default_rng(100)
    ids=np.unique(np.r_[rng.integers(0,n,size=150),0,n-1,np.flatnonzero(np.diff(t)==0)[:15]])
    for i in ids:
        lo=t.searchsorted(t[i]-w,side='right'); hi=t.searchsorted(t[i],side='right')
        a=x[lo:hi].tolist(); b=y[lo:hi].tolist(); k=int(hi-lo)
        vx=k*sum(v*v for v in a)-sum(a)**2; vy=k*sum(v*v for v in b)-sum(b)**2
        cv=k*sum(v*u for v,u in zip(a,b))-sum(a)*sum(b)
        if vx and vy: assert abs(target[i]-cv/(vx*vy)**.5)<1e-14
        else: assert np.isnan(target[i])
    print('case',n,w,'exact_checks',len(ids),flush=True)
    run('fused',cpp,target)
    run('pandas_peers',pandas,target)
    dataset=pl.DataFrame(dict(t=t,x=x,y=y)).to_arrow()
    c.register("dataset",dataset)
    run('duck',duck,target)
    run('polars_sum_by',polars_by,target)
    run('polars_group_sum',polars_group,target)
    if n<=100000: run('polars_stock',polars_stock,target)
if __name__=='__main__':
    print('pandas',pd.__version__,flush=True)
    t=np.array([0,1,1,2],dtype=np.int64)
    x=np.array([0,1,2,7],dtype=np.int64)
    y=np.array([0,2,0,4],dtype=np.int64)
    z=np.empty(len(t))
    assert f(t,x,y,4,2,z)==1
    np.testing.assert_allclose(z,[np.nan,0,0,np.corrcoef(x[1:],y[1:])[0,1]],atol=1e-14,equal_nan=True)
    assert f(t,x+10**6,y,4,2,z)==0
    assert f(t[::-1].copy(),x,y,4,2,z)==0
    assert f(t,x,y,4,0,z)==0
    assert f(t,x,y,4_000_001,2,z)==0
    print("peer, left cutoff, zero-variance, overflow, sort and window-width controls passed",flush=True)
    for k,w in [(10000,1800),(100000,1800),(10_000_000,1800),(10_000_000,60)]:
        test(k,w)
