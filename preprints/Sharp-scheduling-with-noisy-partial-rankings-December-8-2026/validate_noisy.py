from itertools import combinations, product
from math import comb,isqrt
from random import Random
from bisect import insort

def cost(a,b,p):
    if b<=p: return b
    if a<=p: return a+p
    return 2*min(a,b)

def anchor(r):
    return r+1 if r<=3 else 1+isqrt(2*(r-1)**2)

def event(xs,I,rr):
    B=len(I)
    O=[j for j in range(len(xs)) if j not in I]
    t=p=0; S=[]
    done={j:0 for j in O if xs[j]==0}
    def advance(target,with_ranked=False):
        nonlocal t,p
        assert target>=p
        live=[j for j in O if j not in done]
        def to(z):
            return t+int(with_ranked)*(z-p)+sum(min(xs[j],z)-p for j in live)
        for j in live:
            if xs[j]<=target: done[j]=to(xs[j])
        t=to(target);p=target
    for i,j in enumerate(I):
        a=xs[j];r=B-i
        if rr and r==1:
            t+=min(p,a)
            if a>p: advance(a,True)
        else:
            h=B+1-anchor(r)
            advance(S[h-1] if h>0 else 0)
            t+=a
        done[j]=t
        insort(S,a)
    advance(max([p]+[xs[j] for j in O]))
    return sum(done.values())

def pair(xs,I,rr):
    B=len(I);O=[j for j in range(len(xs)) if j not in I]
    C=sum(xs)+sum(xs[i] for i,j in combinations(I,2))+2*sum(min(xs[i],xs[j]) for i,j in combinations(O,2))
    p=0;S=[]
    for i,j in enumerate(I):
        a=xs[j];r=B-i
        if rr and r==1:
            C+=sum(cost(a,xs[k],p) for k in O)
        else:
            h=B+1-anchor(r)
            p=S[h-1] if h>0 else 0
            C+=sum(min(p,xs[k])+a*(p<xs[k]) for k in O)
        insort(S,a)
    return C

def world(xs,K,check_exact):
    n=len(xs)
    OPT=sum(xs)+sum(min(a,b) for a,b in combinations(xs,2))
    total=winv=0
    for I in combinations(range(n),K):
        a=event(xs,I,True);b=event(xs,I,False)
        if check_exact: assert a==pair(xs,I,True) and b==pair(xs,I,False)
        total+=3*a+13*b
        winv+=sum(max(0,xs[i]-xs[j]) for i,j in combinations(I,2))
    assert winv==comb(n-2,K-2)*sum(max(0,a-b) for a,b in combinations(xs,2))
    den=985*n*(n-1)
    num=2*den-K*985*(n-1)-(3*985-2*1393)*K*(n-K)
    cost_num=16*(comb(n,K)*num*OPT*(K-1)+den*(K-1+18*(n-K))*winv)
    assert total*den*(K-1)<=cost_num
    return 2*comb(n,K)
if __name__=='__main__':
    rng=Random(7412); count=0;c=0
    for n in range(4,9):
        cases=list(product(range(2),repeat=n))
        cases += [tuple(rng.randrange(10) for _ in range(n)) for _ in range(70)]
        cases += [tuple(3**rng.randrange(20) for _ in range(n)) for _ in range(50)]
        for xs in cases:
            for K in range(3,n):
                c+=world(xs,K,True)
                count+=1
    print(count,'worlds,',c,'exact event/pair branch checks including error-bound and inversion sampling identity')
