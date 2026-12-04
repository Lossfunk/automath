"""Monotone one-sided mixture versus the least favorable boundary population."""
from functools import lru_cache
from math import comb,log
from scipy.stats import betabinom
from gate import ALPHA_DEN,logcombi

def exact_mix(N,n,s,T,den=ALPHA_DEN):
    if T<0:return True
    if T>=N:return False
    if s>T:return True
    f=n-s
    if f>N-T:return False
    lo=T+1;hi=N-f
    if lo>hi:return False
    required=(N-T)*comb(T,s)*comb(N-T,f)*den
    term=comb(lo,s)*comb(N-lo,f)
    total=term
    for k in range(lo,hi):
        if total>required:return True
        term=term*(k+1)*(N-k-f)//((k+1-s)*(N-k))
        total+=term
    return total>required

@lru_cache(None)
def cutoff_mix(N,n,T,_J):
    if T<0:return 0
    if T>=N:return n+1
    # Below this count, the unconstrained mode is no higher than T,
    # hence no alternative K > T has likelihood larger than the null.
    safe=max(0,n-(N-T),(n*(T+1)+N)//(N+1))
    top=min(n+1,T+1)
    lo,hi=min(safe,top),top
    while lo<hi:
        s=(lo+hi)//2; f=n-s
        tail=betabinom.sf(T-s,N-n,s+1,f+1)
        ll=(float(logcombi(N+1,n+1)) - float(logcombi(T,s))
            - float(logcombi(N-T,f)) - log(N-T))
        guess=(tail>0 and ll+log(tail)>log(ALPHA_DEN))
        if guess:hi=s
        else:lo=s+1
    ok=lambda s: s>n or exact_mix(N,n,s,T)
    if ok(lo) and (lo==0 or not ok(lo-1)):
        return lo
    # Numerical beta-binomial tail rounding cannot affect a returned cutoff.
    hi=lo if ok(lo) else top
    lo=min(safe,top) if ok(lo) else lo+1
    while lo<hi:
        q=(lo+hi)//2
        if ok(q):hi=q
        else:lo=q+1
    assert ok(lo) and (lo==0 or not ok(lo-1))
    return lo
