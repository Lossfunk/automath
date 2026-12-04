"""Defer exact task labels without changing the scheduled release audit."""
import argparse
from functools import lru_cache
import heapq
import json
import numpy as np
from gate import ALPHA_DEN,exact_upper_tail
from replay import setup,looks
from onesided import cutoff_mix
from scipy.stats import hypergeom

@lru_cache(None)
def cutoff(N,n,T,J):
    if T<0:return 0
    if T>=N:return n+1
    lo,hi=0,n+1
    while lo<hi:
        s=(lo+hi)//2
        if s>n or hypergeom.sf(s-1,N,T,n) < 1/(ALPHA_DEN*J):
            hi=s
        else:
            lo=s+1
    # Floating point proposes a cutoff, but both sides are verified exactly.
    while lo<=n and not exact_upper_tail(N,n,lo,T,ALPHA_DEN*J):lo+=1
    while lo>0 and exact_upper_tail(N,n,lo-1,T,ALPHA_DEN*J):lo-=1
    return lo

def reference(y,c,pts,rs):
    yy=y.cumsum(dtype=np.int64);cc=c.cumsum(dtype=np.int64)
    for n,(P,F) in zip(pts,rs):
        if yy[n-1]>=P:
            return dict(decision="pass",look=n,scored=n,reads=int(cc[n-1]))
        if n-yy[n-1]>=F:
            return dict(decision="fail",look=n,scored=n,reads=int(cc[n-1]))
    n=pts[-1]
    return dict(decision="abstain",look=n,scored=n,reads=int(cc[n-1]))

def replay(y,b,c,pts,rs,how):
    nold=0; ps=0; fs=0; reads=0
    plus=[]; minus=[]; seen=set()
    for n,(P,F) in zip(pts,rs):
        for i in range(nold,n):
            if how=="arrival":
                heapq.heappush(plus,(i,i));heapq.heappush(minus,(i,i))
            else:
                # High existing score favors a quick exact failure certificate.
                # A simple published heuristic for fast approvals uses low scores.
                heapq.heappush(plus,(int(b[i]),i));heapq.heappush(minus,(-int(b[i]),i))
        nold=n
        while True:
            if ps>=P:
                return dict(decision="pass",look=n,scored=len(seen),reads=reads)
            if fs>=F and n-fs<P:
                return dict(decision="fail",look=n,scored=len(seen),reads=reads)
            if n-fs<P and n-ps<F:
                break
            if len(seen)==n:
                raise AssertionError((ps,fs,n,P,F))
            if how=="fail-first":
                target=minus
            else:
                # Policy may use previously seen scores but never uncharged gold.
                # When either pole can already be ruled out, collect what best
                # resolves the remaining pole; otherwise prefer closer count.
                canP=n-fs>=P;canF=n-ps>=F
                if not canP:
                    want=(n-F+1-ps)<(F-fs)
                elif not canF:
                    want=(P-ps)<=(n-P+1-fs)
                else:
                    want=(P-ps)<(F-fs)
                target=plus if want else minus
            while target[0][1] in seen:heapq.heappop(target)
            _,i=heapq.heappop(target)
            assert i<n
            seen.add(i);reads+=int(c[i])
            if y[i]: ps+=1
            else:fs+=1
    return dict(decision="abstain",look=pts[-1],scored=len(seen),reads=reads)

def trials(f,count,cap,style="spending"):
    y,b,c=setup(f);N=len(y)
    active=np.flatnonzero(b<=94)
    M=len(active); pts=looks(M,min(cap,M))
    gold=int(y.sum())
    T={str(q): (q*N+99)//100 for q in (15,20,25,30,35,40,45,50)}
    T.update({f"local_{i:+}":gold+(i*N+199)//200 for i in (-2,-1,0,1,2)})
    critical=cutoff if style=="spending" else cutoff_mix
    r={k:[(critical(M,n,t-1,len(pts)),critical(M,n,M-t,len(pts))) for n in pts] for k,t in T.items()}
    rows=[]
    for seed in range(count):
        ids=np.random.default_rng(20261204+seed).permutation(active)[:pts[-1]]
        yy,bb,cc=y[ids],b[ids],c[ids]
        row={}
        for k in T:
            ref=reference(yy,cc,pts,r[k])
            row[k]={"full-at-look":ref}
            for how in ("arrival","fail-first","direction"):
                a=replay(yy,bb,cc,pts,r[k],how)
                assert (a["decision"],a["look"])==(ref["decision"],ref["look"]),(f,seed,k,how,a,ref)
                assert a["reads"]<=ref["reads"], (f,seed,k,how,a,ref)
                row[k][how]=a
        rows.append(row)
    return dict(N=N,active=M,gold=gold,thresholds=T,looks=pts,rows=rows)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--seeds",type=int,default=64)
    p.add_argument("--cap",type=int,default=2400)
    p.add_argument("--style",choices=["spending","one-sided"],default="spending")
    a=p.parse_args()
    print(json.dumps({k:trials(k,a.seeds,a.cap,a.style) for k in ("llama","gemma")}))
