#!/usr/bin/env python3
"""Executable scout for a deterministic mergeable regression split finder."""
from collections import Counter
from fractions import Fraction
from random import Random
from heapq import heappush, heappop, heapify

def compress(U, K, buckets):
    buckets = dict(buckets)
    limit = sum(buckets.values())//K
    queue=[]
    live={}
    stamp=0
    def active(u):
        return 1<=u<U and (buckets.get(2*u,0)>0 or buckets.get(2*u+1,0)>0)
    def submit(u):
        nonlocal stamp
        if active(u) and u not in live:
            stamp+=1; live[u]=stamp
            heappush(queue,(u,stamp))
    for v,w in list(buckets.items()):
        assert w>0 and (v>=U or w<=limit)
        submit(v//2)
    initial_size=len(buckets)
    height=U.bit_length()-1
    moves=0
    steps=0
    while live:
        u,t=heappop(queue)
        if live.get(u)!=t:
            continue
        del live[u]
        steps+=1
        fine=buckets.get(2*u,0)+buckets.get(2*u+1,0)
        coarse=buckets.get(u,0)
        if fine and fine+coarse<=limit:
            buckets[u]=fine+coarse
            buckets.pop(2*u,None); buckets.pop(2*u+1,None)
            moves+=1
            for v in (u//2,u,2*u,2*u+1):
                live.pop(v,None)
                submit(v)
        assert len(live)<=len(buckets)<=initial_size
        if len(queue)>2*len(live)+8:
            queue=list(live.items());heapify(queue)
    assert steps<=(5*height+1)*initial_size
    assert len(buckets)<=4*K+1
    assert all(v>=U or w<=limit for v,w in buckets.items())
    for v,w in buckets.items():
        if v>1:
            assert w+buckets.get(v^1,0)+buckets.get(v//2,0)>limit
    return Counter(buckets),moves

def merged(U,K,a,b):
    return compress(U,K,a+b)[0]
def digest(U,K,records,weighted=lambda y:1):
    s=Counter()
    for i in range(0,len(records),K):
        buf=Counter()
        for x,y in records[i:i+K]:
            w=weighted(y)
            if w:buf[U+x]+=w
        s=merged(U,K,s,buf)
    return s

def endpoint(U,v):
    level=v.bit_length()-1
    length=U>>level
    return (v-(1<<level)+1)*length

def evaluate_events(U, N, count, sums, M):
    events={0:[0,0], N:[0,0]}
    for j,buckets in enumerate((count,sums)):
        for v,w in buckets.items():
            r=endpoint(U,v)
            if r<=N:
                events.setdefault(r,[0,0])[j]+=w
    n,s=sum(count.values()),sum(sums.values())
    nl=sl=0
    for j,(dn,ds) in sorted(events.items()):
        nl+=dn; sl+=ds
        yield j,nl,sl,surrogate(M,nl,sl)+surrogate(M,n-nl,s-sl)

def surrogate(M,n,s):
    assert n>=0 and s>=0
    mean=min(Fraction(M),Fraction(s,n)) if n else Fraction(M)
    return 2*mean*s-mean*mean*n

def audit():
    rng=Random(131)
    trials=0; merges=0
    for _ in range(350):
        N=rng.choice([1,3,9,18,37,63,64,127,513,1023,1024])
        U=1<<(N-1).bit_length(); H=U.bit_length()-1
        M=rng.choice([0,1,4,32])
        m=rng.randrange(1,1100)
        K=rng.choice([1,2,4,8,19,32,70,250])
        vals=[(rng.randrange(N),rng.randrange(M+1)) for i in range(m)]
        if rng.random()<.6:vals.sort(reverse=rng.choice([False,True]))
        ix=[0,m]+[rng.randrange(m+1) for k in range(10)]
        ix.sort()
        leaf=[(digest(U,K,vals[i:j]),digest(U,K,vals[i:j],lambda y:y)) for i,j in zip(ix,ix[1:])]
        while len(leaf)>1:
            a=leaf.pop(rng.randrange(len(leaf)));b=leaf.pop(rng.randrange(len(leaf)))
            leaf.append(tuple(merged(U,K,x,y) for x,y in zip(a,b)));merges+=1
        d, g=leaf.pop()
        nc=Counter(x for x,_ in vals); sc=Counter()
        for x,y in vals:sc[x]+=y
        m2=sum(sc.values())
        ev=list(evaluate_events(U,N,d,g,M))
        pred=max(ev,key=lambda q:(q[-1],-q[0]))[0]
        exact=[]
        miss_exact=[]
        pred_miss = min(ev,key=lambda q: (min(q[2],q[1]-q[2])+min(m2-q[2],(m-q[1])-(m2-q[2])), q[0]))[0] if M==1 else None
        n=s=0;eidx=0
        for j in range(N+1):
            if j:
                n+=nc[j-1];s+=sc[j-1]
            if eidx+1<len(ev) and ev[eidx+1][0]<=j:
                eidx+=1
            _,n0,s0,value=ev[eidx]
            assert 0<=n-n0<=Fraction(H*m,K)
            assert 0<=s-s0<=Fraction(H*m2,K)
            truth=surrogate(M,n,s)+surrogate(M,m-n,m2-s)
            assert abs(value-truth)<=Fraction(6*M*M*m*H,K)
            exact.append(truth)
            if M==1:
                miss_exact.append(min(s,n-s)+min(m2-s,(m-n)-(m2-s)))
        assert max(exact)-exact[pred]<=Fraction(12*M*M*m*H,K)
        if M==1:
            assert 2*(max(exact)-exact[pred])<=Fraction(24*m*H,K)
            assert miss_exact[pred_miss]-min(miss_exact)<=Fraction(8*m*H,K)
        trials+=1
    print(f'{trials} seeded streams; {merges} arbitrary-tree merges; all exhaustive ranks, costs and split guarantees passed')
if __name__=='__main__':audit()
