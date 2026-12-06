from importlib.metadata import version
import time,sys,random,statistics
from fractions import Fraction
import numpy as np
import xarray as xr
import dask
import dask.array as da
import numpy_groupies as ng
from exact_datetime import exact_group_mean,NAT

def prepare(parquet):
    import duckdb
    c=duckdb.connect(config={'threads':4})
    a=c.execute("""
select epoch_ns(tpep_pickup_datetime) t,PULocationID::INT g
from read_parquet($filename)
where tpep_pickup_datetime >= '2025-01-01' and tpep_pickup_datetime < '2025-02-01' and PULocationID is not null
order by tpep_pickup_datetime,PULocationID
""",{'filename':parquet}).fetchnumpy()
    a['g']=np.unique(a['g'],return_inverse=True)[1].astype(np.int64)
    np.savez('pickup.npz',**a)

def reference(t,g,K,rounding="nearest_even"):
    s=[0]*K;c=[0]*K
    for i,j in zip(t.tolist(),g.tolist()):
        if i!=NAT:s[j]+=i;c[j]+=1
    return np.array([(round(Fraction(n,m)) if rounding=="nearest_even" else n//m) if m else NAT
                     for n,m in zip(s,c)],dtype=np.int64)

def controls():
    # Signed extremes, empty labels, NaT and sparse groups over uneven blocks.
    m=int(np.datetime64('2025-01-01','ns').view(np.int64))
    t=np.array([m+1,m+3,m+15,NAT,m+19,NAT,-2**63+1,2**63-1,-2],np.int64)
    g=np.array([0,0,1,1,1,2,3,3,3],np.int64); groups=np.arange(5)
    r=reference(t,g,5)
    for c in [1,2,4,9]:
        a=da.from_array(t.view('datetime64[ns]'),chunks=c)
        for rounding in ("floor","nearest_even"):
            z,gs=exact_group_mean(a,g,groups,rounding=rounding)
            assert np.array_equal(z.compute().view(np.int64),reference(t,g,5,rounding)),(c,z.compute(),r)
            assert np.array_equal(gs,groups)
    rng=np.random.default_rng(617)
    for _ in range(10):
        t=rng.integers(-2**63,2**63-1,1025,dtype=np.int64);t[::9]=NAT
        g=rng.integers(0,63,len(t));r=reference(t,g,64)
        for c in (31,119,333):
            z,gs=exact_group_mean(da.from_array(t.view('datetime64[ns]'),chunks=c),g,np.arange(64))
            assert np.array_equal(z.compute().view(np.int64),r)
        z,gs=exact_group_mean(t.view('datetime64[ns]'),g,np.arange(64))
        assert np.array_equal(z.view(np.int64),r)
    print("signed-extreme, empty, native eager and 34 Dask chunk-layout controls passed",flush=True)

def run(t,g,name,repeat=3):
    print('case',name,len(t),'NaT',np.count_nonzero(t==NAT),flush=True)
    K=g.max()+1; groups=np.arange(K);target=reference(t,g,K)
    print('groups',K,'allmissing',np.count_nonzero(target==NAT),flush=True)
    rg=g
    dt=t.view('datetime64[ns]'); x=da.from_array(dt,chunks=131072)
    wrapped=xr.DataArray(x,dims=['packet'],coords={'station':('packet',rg)})
    def xarray(use):
        with xr.set_options(use_flox=use):
            out=wrapped.groupby('station').mean(skipna=True)
            return out.compute().values,len(out.data.dask)
    def limb():
        out,_=exact_group_mean(x,rg,groups)
        return out.compute(),len(out.dask)
    def exact_eager():
        out=ng.aggregate(rg,dt,func='nanmean',size=K,fill_value=np.datetime64('NaT','ns'))
        return out,0
    def limb_eager():
        out,_=exact_group_mean(dt,rg,groups)
        return out,0
    methods={'flox':lambda:xarray(True),'native_xarray':lambda:xarray(False),
        'two_limb':limb,'numpy_groupies_eager':exact_eager,'two_limb_eager':limb_eager}
    timings={m:[] for m in methods}
    err={}
    order=list(methods)
    rng=random.Random(71)
    for _ in range(repeat):
        rng.shuffle(order)
        for m in order:
            try:
                ts=time.perf_counter()
                out,tasks=methods[m]()
                timings[m].append(1000*(time.perf_counter()-ts))
                assert out.dtype==np.dtype('datetime64[ns]'),out.dtype
                z=out.view(np.int64)
                if m.startswith('two_limb') or m=='numpy_groupies_eager':assert np.array_equal(z,target), (m,z,target)
                err[m]=(np.count_nonzero(z!=target), max(abs(int(a)-int(b)) for a,b in zip(z,target)),tasks)
            except Exception as e:
                if m.startswith('two_limb'):raise
                print(m,type(e).__name__,e,flush=True)
                methods[m]=lambda:(_ for _ in ()).throw(ValueError('unsupported'))
    for k, v in timings.items():
        if v:print(k,'median ms',round(statistics.median(v),3),'errors, max ticks, tasks',err[k],flush=True)
    if name=='deliberately_masked':
        lo=int(t[t!=NAT].min());hi=int(t.max())
        if 'flox' in err:
            zz=xarray(True)[0].view(np.int64)
            print('flox out-of-month',np.count_nonzero((zz!=NAT)&((zz<lo)|(zz>hi))),
                'minimum repr',zz.min().view('datetime64[ns]'),flush=True)
    floor=reference(t,g,K,'floor')
    xx=xarray(False)[0].view(np.int64)
    print('native_xarray floor discrepancies',np.count_nonzero(floor!=xx),
          'max ticks',max(abs(int(u)-int(v)) for u,v in zip(floor,xx)),flush=True)

if __name__=='__main__':
    if len(sys.argv)==2:prepare(sys.argv[1])
    else:
        print(*(version(p) for p in ('xarray','dask','flox','numpy-groupies','numpy')),flush=True)
        with dask.config.set(scheduler='threads',num_workers=4):
            controls()
            a=np.load('pickup.npz');t=a['t'];g=a['g']
            run(t,g,'unmasked')
            tt=t.copy();tt[::19]=NAT
            run(tt,g,'deliberately_masked')
