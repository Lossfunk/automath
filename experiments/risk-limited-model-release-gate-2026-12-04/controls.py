import itertools
import json
from fractions import Fraction
from math import comb,prod
import numpy as np
from gate import proposal,exact_proposal,verify_max,exact_upper_tail
from onesided import exact_mix,cutoff_mix

rng=np.random.default_rng(55301)
envelopes=0
for _ in range(1800):
    N=rng.integers(2,8,rng.integers(1,5))
    n=np.array([rng.integers(0,h+1) for h in N])
    s=np.array([rng.integers(0,h+1) for h in n])
    feas=[range(int(a),int(z-b+a+1)) for z,b,a in zip(N,n,s)]
    T=int(rng.integers(s.sum(),(N-n+s).sum()+1))
    K=proposal(N,n,s,T)
    if not verify_max(N,n,s,T,K):K=exact_proposal(N,n,s,T)
    assert verify_max(N,n,s,T,K)
    def mass(k):
        return prod(comb(h,a)*comb(z-h,b-a) for z,b,a,h in zip(N,n,s,k))
    assert mass(K)==max(mass(k) for k in itertools.product(*feas) if sum(k)<=T)
    envelopes+=1

monotonic=0
finite=0
spent=0
for N in range(2,21):
    for T in range(N):
        R=[[exact_mix(N,n,s,T) for s in range(n+1)] for n in range(N+1)]
        for n,line in enumerate(R):
            cutoff=next((i for i,x in enumerate(line) if x),n+1)
            assert cutoff==cutoff_mix(N,n,T,1) and all(line[cutoff:])
            monotonic+=1
            for s in range(n+1):
                prob=sum(comb(T,k)*comb(N-T,n-k) for k in range(s,min(n,T)+1)
                    if 0<=n-k<=N-T)
                assert exact_upper_tail(N,n,s,T,360)==(360*prob<comb(N,n))
                spent+=1
        for k in range(T+1):
            prev={0:Fraction(1)};hits=Fraction()
            for n in range(1,N+1):
                cur={}
                for s,prob in prev.items():
                    p=Fraction(k-s,N-n+1)
                    for u,q in ((s,1-p),(s+1,p)):
                        if q==0:continue
                        if R[n][u]:hits+=prob*q
                        else:cur[u]=cur.get(u,Fraction())+prob*q
                prev=cur
            assert hits<=Fraction(1,40)
            finite+=1
print(json.dumps(dict(composite_maxima=envelopes,monotone_mixture_rows=monotonic,
    fixed_tail_checks=spent,complete_prefix_risk_enumerations=finite,violations=0)))
