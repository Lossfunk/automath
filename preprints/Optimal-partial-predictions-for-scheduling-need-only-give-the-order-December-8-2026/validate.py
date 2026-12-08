"""Exact finite validation, not a speed benchmark. Python 3 stdlib only."""
from itertools import combinations
from math import isqrt, comb
from random import Random

def anchor(r):
    return {1:2, 2:3, 3:4}.get(r, 1+isqrt(2*(r-1)**2))

def event(xs, I, rr):
    n=len(xs); K=len(I)
    order=sorted(I, key=lambda i:(-xs[i],i))
    others=[j for j in range(n) if j not in I]
    comp={j:0 for j in others if xs[j]==0}
    observed={}; t=p=0
    def advance(target, extra=0):
        nonlocal t,p
        assert target>=p
        unfinished=[j for j in others if j not in comp]
        def wall(q):
            return t+extra*(q-p)+sum(min(q,xs[j])-p for j in unfinished)
        for j in unfinished:
            if xs[j]<=target: comp[j]=wall(xs[j])
        t=wall(target);p=target
    for r in range(K,0,-1):
        j=order[r-1]
        a=xs[j]  # simulator completion stop; never used to set a cutoff
        if rr and r==1:
            assert p<=a
            t+=p # largest known catches up alone
            advance(a,extra=1) # simulation advances to its completion signal
            comp[j]=t
        else:
            s=anchor(r)
            advance(observed[s] if s<=K else 0)
            t+=a;comp[j]=t
        observed[r]=a
    advance(max(max((xs[j] for j in others),default=0),p))
    assert len(comp)==n
    return sum(comp.values())

def pair(xs,I,rr):
    I=sorted(I,key=lambda i:(-xs[i],i))
    O=[j for j in range(len(xs)) if j not in I]
    q=sum(xs)+sum(min(xs[i],xs[j]) for i,j in combinations(I,2))
    q+=2*sum(min(xs[i],xs[j]) for i,j in combinations(O,2))
    for r,i in enumerate(I,1):
        if r==1 and rr:
            q+=sum(xs[j] if xs[j]<=xs[I[2]] else 2*min(xs[i],xs[j]) for j in O)
        else:
            s=anchor(r); z=xs[I[s-1]] if s<=len(I) else 0
            q+=sum(min(z,xs[j])+xs[i]*(z<xs[j]) for j in O)
    return q

def check_global(xs,K):
    n=len(xs)
    opt=sum(xs)+sum(min(a,b) for a,b in combinations(xs,2))
    weighted=0
    for I in combinations(range(n),K):
        v=[event(xs,I,rr) for rr in (True,False)]
        assert v==[pair(xs,I,rr) for rr in (True,False)]
        weighted+=3*v[0]+13*v[1]
    # Lower rational bound on sqrt(2) makes RHS smaller.
    denominator=985*n*(n-1)
    numerator=2*denominator-K*985*(n-1)-(3*985-2*1393)*K*(n-K)
    assert weighted*denominator<=16*comb(n,K)*numerator*opt
    return 2*comb(n,K)

def prefix_count(max_K):
    n=0
    for K in range(3,max_K+1):
        for h in range(1,K+2):
            def subtotal(rr):
                f=0
                for r in range(1,K+1):
                    s=min(K+1,1 if rr and r==1 else anchor(r))
                    f+=s*(r<=h)-h*(r==h)+h*(s<h)
                return f + (min(h,3)-1 if rr else 0)
            value=3*subtotal(True)+13*subtotal(False)
            assert 985*(value+32*h)<=16*1393*h*(h+1),(K,h)
            n+=1
    return n

if __name__=='__main__':
    rng=Random(20261208)
    checks=0
    for n in range(4,10):
        fixtures=[[0]*n,[1]*n,list(range(n)),[0]*(n-1)+[1], [1]*(n-1)+[1000]]
        fixtures += [[rng.randrange(9) for _ in range(n)] for _ in range(12)]
        fixtures += [[2**rng.randrange(20) for _ in range(n)] for _ in range(12)]
        for xs in fixtures:
            for K in range(3,n):
                checks+=check_global(xs,K)
    print(f'{checks} exact event/pair comparisons and all-sample competitive checks')
    print(f'{prefix_count(300)} exact integer capped cohort prefix checks')
