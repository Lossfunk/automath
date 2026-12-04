"""Anytime finite-population release gate; exact arithmetic at every decision."""
from math import comb
from fractions import Fraction
from functools import lru_cache
import numpy as np
from scipy.special import gammaln
from scipy.stats import hypergeom

# One-sided 1/40 on each side yields at most 1/20 for the joint two-sided gate.
ALPHA_DEN=40
FACT=gammaln(np.arange(20001)+1)

def pieces(N,n,s):
    lo=s
    f=n-s
    k=np.arange(lo,N-f,dtype=np.int64)
    return (k+1)*(N-k-f), (k+1-s)*(N-k)

def ratio(N,n,s,k):
    f=n-s
    return Fraction((k+1)*(N-k-f),(k+1-s)*(N-k))

def logcombi(n,k):
    return FACT[n]-FACT[k]-FACT[n-k]

def proposal(N,n,s,T):
    # Pick a prefix of nonincreasing likelihood increments in each stratum.
    # Stable ranking keeps within-stratum prefixes on ties.
    a,b=zip(*(pieces(int(Nh),int(nh),int(sh)) for Nh,nh,sh in zip(N,n,s)))
    rr=np.concatenate([x/y for x,y in zip(a,b)])
    H=np.repeat(np.arange(len(N)),[len(z) for z in a])
    positive=rr>1
    k=min(T-int(s.sum()),int(positive.sum()))
    if k==0: return s.copy()
    rr=rr[positive]; H=H[positive]
    if len(rr)==k: return s+np.bincount(H,minlength=len(N))
    ids=np.argpartition(-rr,k-1)[:k]
    # Tied ratios may be assigned to any group; within it, take the prefix.
    return s+np.bincount(H[ids],minlength=len(N))

def verify_max(N,n,s,T,K):
    """Check the common exact exchange price of a candidate extremum."""
    if not (np.all(s<=K) and np.all(K<=N-(n-s))): return False
    if int(K.sum())>T: return False
    lower=Fraction(1); upper=None
    for N0,n0,s0,k in zip(map(int,N),map(int,n),map(int,s),map(int,K)):
        if k<N0-(n0-s0): lower=max(lower,ratio(N0,n0,s0,k))
        if k>s0:
            l=ratio(N0,n0,s0,k-1)
            upper=l if upper is None else min(upper,l)
    if int(K.sum())<T: return lower==1 and (upper is None or upper>=1)
    return upper is None or lower<=upper

def exact_proposal(N,n,s,T):
    import heapq
    K=list(map(int,s))
    N=list(map(int,N));n=list(map(int,n));s=list(map(int,s))
    h=[]
    for j in range(len(N)):
        if K[j]<N[j]-(n[j]-s[j]):
            l=ratio(N[j],n[j],s[j],K[j])
            if l>1: h.append((-l,j))
    heapq.heapify(h)
    for _ in range(T-sum(K)):
        if not h:break
        _,j=heapq.heappop(h)
        K[j]+=1
        if K[j]<N[j]-(n[j]-s[j]):
            l=ratio(N[j],n[j],s[j],K[j])
            if l>1: heapq.heappush(h,(-l,j))
    return np.asarray(K)

def log_ratio(N,n,s,K):
    f=n-s
    return float((logcombi(N,n)-np.log(n+1)-logcombi(K,s)-logcombi(N-K,f)).sum())

@lru_cache(maxsize=200000)
def C(x,y): return comb(x,y)

def exact_reject(N,n,s,K,den=ALPHA_DEN):
    a=1; b=den
    for N0,n0,s0,k in zip(map(int,N),map(int,n),map(int,s),map(int,K)):
        a*=C(N0,n0)
        b*=(n0+1)*C(k,s0)*C(N0-k,n0-s0)
    return a>b

def gate(N,n,s,T):
    # Null K_total <= T. Front-loading randomization by stratum is predictable
    # and does not appear in the likelihood ratio.
    if int(s.sum())>T: return True
    if T>=int((N-(n-s)).sum()): return False
    if len(N)==1:
        N0,n0,s0=map(lambda x:int(x[0]),(N,n,s))
        mode=s0*(N0+1)//n0 if n0 else T
        K=np.array([min(T,max(s0,min(N0-(n0-s0),mode)))])
    else:
        K=proposal(N,n,s,T)
    if log_ratio(N,n,s,K)<np.log(ALPHA_DEN)-1e-8: return False
    if not verify_max(N,n,s,T,K):
        K=exact_proposal(N,n,s,T)
        assert verify_max(N,n,s,T,K)
    return exact_reject(N,n,s,K)

def exact_upper_tail(N,n,s,K,den):
    # P_K(S >= s) < 1/den, evaluated over integers.
    right=min(n,K)
    if s>right:return True
    left=max(0,n-(N-K))
    if s<=left:return False
    total=C(N,n)
    term=C(K,s)*C(N-K,n-s)
    mass=term
    for j in range(s,right):
        if den*mass>=total:return False
        term=term*(K-j)*(n-j)//((j+1)*(N-K-n+j+1))
        mass+=term
    return den*mass<total

def cp(N,n,s,T,num_looks):
    if s>T:return True
    if T>=N-(n-s):return False
    den=ALPHA_DEN*num_looks
    return (hypergeom.sf(s-1,N,T,n)<1/den+1e-12 and exact_upper_tail(N,n,s,T,den))
