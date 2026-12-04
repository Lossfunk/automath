"""Isolate the safe n+L padding change, holding the real FFT backend fixed."""
import json,statistics,time
import numpy as np
from scipy import fft
from replay import K,native,acovf

def power(z):
    return z.real*z.real+z.imag*z.imag

def acov(x,L,mode):
    v=~np.isnan(x)
    x=x.copy()
    x[~v]=0
    x=x-x.sum()/v.sum()
    x[~v]=0
    n=len(v)
    P=fft.next_fast_len(n+L if mode.endswith("short") else 2*n-1,real=True)
    if mode.startswith("runs"):
        d=native(v,L)[0]
    else:
        d=np.rint(fft.irfft(power(fft.rfft(v.astype(np.float64),n=P)),n=P)[:L+1]).astype(np.int64)
    numerator=fft.irfft(power(fft.rfft(x,n=P)),n=P)[:L+1]
    return numerator/np.maximum(d,1),d,P

def main():
    x=np.load("power.npy")
    L=1440
    modes=["both-full","runs-full","both-short","runs-short"]
    v=~np.isnan(x)
    truth=native(v,L)[0]
    baseline=acov(x,L,"runs-full")[0]
    times={m:[] for m in modes}
    details={}
    for mode in modes:
        res,d,p=acov(x,L,mode)
        assert np.array_equal(d,truth)
        assert np.allclose(res,baseline,rtol=0,atol=1e-12)
        details[mode]=dict(padding=p,absolute_error=float(np.max(np.abs(res-baseline))))
    for rep in range(5):
        for mode in modes[rep%4:]+modes[:rep%4]:
            t=time.perf_counter()
            acov(x,L,mode)
            times[mode].append(time.perf_counter()-t)
    print(json.dumps(dict(n=len(v),L=L,details=details,
        seconds={m:statistics.median(t) for m,t in times.items()},raw_seconds=times),indent=2))
if __name__=="__main__":
    main()
