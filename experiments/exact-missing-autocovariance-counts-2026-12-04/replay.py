"""Hold numerator constant to benchmark exact power/PM2.5 overlap counts."""
from pathlib import Path
from ctypes import CDLL,c_void_p,c_int,c_uint64
import argparse,inspect,json,math,statistics,time,warnings,zipfile
import numpy as np
import pandas as pd
from scipy import fft
import statsmodels
from statsmodels.tsa.stattools import acovf
assert statsmodels.__version__=="0.14.6"
K=CDLL(str(Path(__file__).with_name("counts.so").resolve()))
K.run_counts.argtypes=[c_void_p,c_int,c_int,c_void_p]
K.run_counts.restype=c_uint64
K.packed_counts.argtypes=K.run_counts.argtypes
K.packed_counts.restype=None

def native(v,L,mode="runs"):
    v=np.ascontiguousarray(v,dtype=np.uint8)
    n=len(v)
    assert 0<=L<n<=2**30
    d=np.empty(L+1,np.int64)
    p=(K.run_counts if mode=="runs" else K.packed_counts)(v.ctypes.data,n,L,d.ctypes.data)
    return d,p

def fft_counts(v,L):
    n=len(v)
    N=fft.next_fast_len(2*n-1,real=True)
    z=fft.rfft(v.astype(np.float64),n=N)
    f=fft.irfft(z.real*z.real + z.imag*z.imag,n=N)[:L+1]
    # An empirical baseline, not a formal error bound.
    return np.rint(f).astype(np.int64)

def make_method(mode):
    source=inspect.getsource(acovf)
    needle='    if adjusted and deal_with_masked and missing == "conservative":\n        d = np.correlate'
    assert source.count(needle)==1
    injected='''    if fft and adjusted and deal_with_masked and missing == "conservative":
        N = _next_regular(2 * len(xo) + 1)
        return _new_kernel(xo, notmask_bool, lag_len, N)

'''
    scope=dict(inspect.unwrap(acovf).__globals__)
    def kernel(x,v,L,N):
        count=(fft_counts(v,L) if mode in ("fft-counts","rfft-both") else
               native(v,L,"packed" if mode=="packed" else "runs")[0])
        count[count==0]=1
        if mode.startswith("rfft"):
            n=fft.next_fast_len(2*len(x)-1,real=True)
            z=fft.rfft(x,n=n)
            num=fft.irfft(z.real*z.real + z.imag*z.imag,n=n)[:L+1]
            return num/count
        z=np.fft.fft(x,n=N)
        num=np.fft.ifft(z*np.conjugate(z))[:L+1]
        return (num/count).real
    scope["_new_kernel"]=kernel
    exec(compile(source.replace(needle,injected+needle),"<pinned acovf comparison>", "exec"),scope)
    return scope["acovf"]
MODES={m:make_method(m) for m in ("runs","fft-counts","packed","rfft-runs","rfft-both")}

def prepare():
    with zipfile.ZipFile("power.zip") as z:
        x=pd.read_csv(z.open("household_power_consumption.txt"),sep=";",usecols=["Global_active_power"],na_values=["?"," "])["Global_active_power"].to_numpy(np.float64)
    assert len(x)==2075259 and int(np.isnan(x).sum())==25979
    np.save("power.npy",x)
    with zipfile.ZipFile("air-inner.zip") as z:
        for station in ("Aotizhongxin","Dingling","Wanshouxigong"):
            name=next(x for x in z.namelist() if "Data_"+station+"_" in x and x.endswith(".csv"))
            d=pd.read_csv(z.open(name))
            assert len(d)==35064 and np.array_equal(d["No"].to_numpy(),np.arange(1,35065))
            np.save("air-"+station+".npy",d["PM2.5"].to_numpy(np.float64))

def direct(v):
    x=v.astype(np.int64);return np.correlate(x,x,"full")[len(x)-1:]
def controls():
    rng=np.random.default_rng(97531)
    eq=0
    for n in range(1,13):
        for mask in range(1<<n):
            v=((mask>>np.arange(n))&1).astype(np.uint8)
            d=direct(v)
            L=int(rng.integers(n))
            x,_=native(v,n-1); y,_=native(v,L)
            z,_=native(v,n-1,"packed")
            assert np.array_equal(x,d) and np.array_equal(y,d[:L+1]) and np.array_equal(z,d)
            eq+=1
    for _ in range(600):
        n=int(rng.integers(13,1025))
        v=(rng.random(n)<rng.random()).astype(np.uint8)
        L=int(rng.integers(n))
        d=direct(v)[:L+1]
        a,_=native(v,L);b,_=native(v,L,"packed")
        assert np.array_equal(a,d) and np.array_equal(b,d) and np.array_equal(fft_counts(v,L),d)
        x=rng.normal(size=n)
        x[v==0]=np.nan
        for demean in [True,False]:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore",RuntimeWarning)
                kw=dict(adjusted=True,missing="conservative",nlag=L,fft=True,demean=demean)
                stock=acovf(x,**kw)
                for mode in ("runs","fft-counts","packed"):
                    improved=MODES[mode](x,**kw)
                    assert np.array_equal(stock,improved,equal_nan=True),(n,L,mode)
    return dict(exhaustive_mask_count=eq,random_masks=600,random_stock_cases=1200)

def benchcase(name):
    if name.startswith("power"):
        x=np.load("power.npy")
        if name=="power-prefix": x=x[:65536]
        L=len(x)-1 if not name.endswith("short") else 1440
    elif name=="fragmented":
        # Same dated prefix with an intentionally fragmented observation pattern.
        x=np.load("power.npy")[:32768].copy()
        x[::2]=np.nan
        L=len(x)-1
    else:
        x=np.load(name+".npy"); L=len(x)-1
    n=len(x);v=~np.isnan(x)
    assert 0<int(v.sum())<n
    r=int(np.count_nonzero(v[1:]&~v[:-1]))+int(v[0])
    exact,p=native(v,L)
    fast=fft_counts(v,L)
    assert np.array_equal(exact,fast)
    # Independent direct denominator on dense/endpoint sample of the largest inputs.
    rng=np.random.default_rng(454)
    sample=np.unique(np.concatenate([np.arange(min(L+1,128)),np.arange(max(0,L-127),L+1),rng.integers(L+1,size=160)]))
    for k in sample:
        assert exact[k]==np.count_nonzero(v[:n-k]&v[k:])
    nzero=int(np.count_nonzero(exact==0))
    stock=n<=65536
    modes=["runs","fft-counts","rfft-runs","rfft-both"]
    if (n//64)*(L+1)<=100_000_000: modes.append("packed")
    if stock: modes.append("stock")
    methods={**MODES,"stock":acovf}
    kw=dict(fft=True, nlag=L,adjusted=True,missing="conservative",demean=True)
    ref=methods["runs"](x,**kw)
    # Complex-FFT route must retain every bit, including signed zeros.
    same={}
    for m in modes:
        y=methods[m](x,**kw); dif=float(np.max(np.abs(ref-y)))
        exact_bits=bool(np.array_equal(ref.view(np.uint64),y.view(np.uint64)))
        if not m.startswith("rfft"):
            assert exact_bits,(name,m,dif)
        else:
            assert np.allclose(ref,y,rtol=0,atol=1e-8),(name,m,dif)
        same[m]={"bitwise_equal":exact_bits,"max_abs_error":dif}
    times={m:[] for m in modes}
    dtime={m:[] for m in ("runs","fft-counts")+ (("packed",) if "packed" in modes else ())}
    repeats=3 if stock else 5
    for rep in range(repeats):
        order=modes[rep%len(modes):]+modes[:rep%len(modes)]
        for m in order:
            t=time.perf_counter()
            y=methods[m](x,**kw)
            times[m].append(time.perf_counter()-t)
        for m in dtime:
            t=time.perf_counter()
            if m=="fft-counts": fft_counts(v,L)
            else: native(v,L,m)
            dtime[m].append(time.perf_counter()-t)
    return dict(name=name,n=n,lags=L+1,observed=int(v.sum()),observed_runs=r,event_pairs=p,
                zero_denominators=nzero,checks=len(sample),equal=same,
                seconds={m:statistics.median(t) for m,t in times.items()},
                denominator_seconds={m:statistics.median(t) for m,t in dtime.items()},
                raw_seconds=times,raw_denominator_seconds=dtime)

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("case");a=ap.parse_args()
    if a.case=="prepare": prepare()
    elif a.case=="controls": print(json.dumps(controls(),indent=2))
    else: print(json.dumps(benchcase(a.case),indent=2))
