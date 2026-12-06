import numpy as np
from scipy.stats import bootstrap, binom
from pathlib import Path
from time import perf_counter
from statistics import median
R = 9999

def numpy_draw(x,rng):
    out = np.empty(R)
    n = len(x); k=n//2
    for i in range(0,R,128):
        J = rng.integers(n,size=(min(128,R-i),n))
        p = x[J]
        p.partition((k-1,k),axis=1)
        out[i:i+len(p)] = p[:,[k-1,k]].mean(1)
    return np.quantile(out,[.025,.975])

def grouped(x,rng):
    v,c = np.unique(x,return_counts=True)
    n = len(x)
    out = np.empty(R)
    for i in range(0,R,128):
        p = rng.multinomial(n,c/n,size=min(128,R-i)).cumsum(axis=1)
        out[i:i+len(p)] = (v[(p<n//2).sum(1)] + v[(p<=n//2).sum(1)])/2
    return np.quantile(out,[.025,.975])

def orderstat(x,rng):
    # Adjacent uniform order statistics. Conditioning on U_(m)=u,
    # the remaining m points are sorted uniforms on (u,1).
    v=np.sort(x); n=len(v); m=n//2
    a=rng.beta(m,m+1,size=R)
    b=a+(1-a)*rng.beta(1,m,size=R)
    low=np.minimum((a*n).astype(int),n-1)
    high=np.minimum((b*n).astype(int),n-1)
    return np.quantile((v[low]+v[high])/2,[.025,.975])

def stock(x,rng):
    v = bootstrap((x,),np.median, method='percentile',n_resamples=R,batch=128,rng=rng).confidence_interval
    return [v.low,v.high]

if __name__ == '__main__':
    for name in ['red','white','danish']:
        x=np.loadtxt(Path(__file__).parent/(name+'.txt'),dtype=np.int64)
        for fn in [numpy_draw,grouped,orderstat,stock]:
            times=[]
            for seed in range(5):
                start=perf_counter(); ans=fn(x,np.random.default_rng(seed));times.append((perf_counter()-start)*1000)
            print(name,fn.__name__,round(median(times),3),ans,flush=True)
    from math import comb, lgamma, log, log1p
    hist={}
    for a in range(17):
        for b in range(17-a):
            c=16-a-b
            ranks=[5]*a+[6]*b+[7]*c
            med=(ranks[7]+ranks[8])/2
            hist[med]=hist.get(med,0)+comb(16,a)*comb(16-a,b)*9**a*3**b*4**c
    prob=sum(k for z,k in hist.items() if z<=6)/16**16
    lo=sum(k for z,k in hist.items() if z<6)/16**16
    # Linear quantile at zero-based index 9748.05. If exactly 9749
    # draws are <=6, the interpolated endpoint is also <=6 only when
    # every one of those 9749 draws is strictly below 6.
    log_extra=lgamma(R+1)-lgamma(9750)-lgamma(R-9749+1)+9749*log(lo)+(R-9749)*log1p(-prob)
    print('fixed-case CDF at 6, sampled cutoff flip probability, log extra interpolation term:',
          prob,binom.sf(9749,R,prob),log_extra)
