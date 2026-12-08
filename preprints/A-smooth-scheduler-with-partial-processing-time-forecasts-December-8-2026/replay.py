from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random
M=F(51,50)
TAU=F(1,400)
def mixed(a,b,z):
    if not z:
        return F(a) if b>0 else F(0)
    q=F(b,z)
    if q<=1:return F(b)
    if q>=M:return F(a)+z*(1+M)/2
    return (a*(q-1)+z*(q*q-1)/2+b*(M-q))/(M-1)
def reference(a):
    return sum(a)+sum(min(x,y) for x,y in combinations(a,2))
def part_cost(a,y,k):
    order=sorted(k,key=lambda j:(y[j],j),reverse=True)
    B=len(order); N=[j for j in range(len(a)) if j not in k]
    z=[max(TAU*y[j],F(y[order[s-1]]) if (s:=3*r//2)<=B else F(0)) for r,j in enumerate(order,1)]
    assert all(x>=y for x,y in zip(z,z[1:]))
    return sum(a)+sum(a[j] for r,j in enumerate(order) for _ in range(r))+2*sum(min(a[i],a[j]) for i,j in combinations(N,2))+sum(mixed(a[j],a[u],z[r]) for r,j in enumerate(order) for u in N)
def target(n,B): return 2-F(B,n)
def subset_result(a,y,B):
    return sum(part_cost(a,y,set(k)) for k in combinations(range(len(a)),B))/comb(len(a),B)
def replay_consistency():
    tests=0; max_r=F(0)
    for n in range(2,9):
        for a in combinations_with_replacement((1,2,5,19),n):
            opt=reference(a)
            for B in range(n+1):
                val=subset_result(a,a,B)
                lim=target(n,B)*opt
                assert val<=lim,(a,B,val,lim)
                if B not in (0,n):max_r=max(max_r,val/lim)
                tests+=1
    print('all-subset perfect input cases:',tests,'max fraction of claimed limit (interior B):',max_r,flush=True)
def replay_smooth():
    rng=Random(731)
    count=0; worst=F(0)
    for n in range(2,17):
        for _ in range(500):
            B=rng.randint(0,n)
            a=[rng.choice((1,1,2,10,100,10**6)) for i in range(n)]
            y=[max(0,x+rng.choice((0,1,2,10,-1,-2,-10))) for x in a]
            k=set(rng.sample(range(n),B))
            err=sum(abs(a[j]-y[j]) for j in k)
            cost=part_cost(a,y,k); base=part_cost(a,a,k)
            assert cost-base<=20500*n*err,(a,y,k,cost,base,err)
            if err:worst=max(worst,(cost-base)/(n*err))
            count+=1
    print('paired same-subset error cases:',count,'largest observed normalized excess:',float(worst),flush=True)
if __name__=='__main__':
    replay_smooth()
    replay_consistency()

def exact_events(a,y,K,X):
    n=len(a)
    known=sorted(K,key=lambda j:(y[j],j),reverse=True)
    unknown=sorted((j for j in range(n) if j not in K),key=lambda j:(a[j],j))
    B=len(known)
    z=[X*max(TAU*y[j],F(y[known[s-1]]) if (s:=3*r//2)<=B else F(0)) for r,j in enumerate(known,1)]
    timeline=[(z[r],1,-r,j) for r,j in enumerate(known)]+[(F(a[j]),0,r,j) for r,j in enumerate(unknown)]
    elapsed=F(0); v=F(0); u=len(unknown); terms=[]
    for vv,kind,_,j in sorted(timeline):
        elapsed+=u*(vv-v)
        v=vv
        if kind==0:u-=1
        else: elapsed+=a[j]
        terms.append(elapsed)
    want=sum(a)+sum(r*a[j] for r,j in enumerate(known))+2*sum(min(a[i],a[j]) for i,j in combinations(unknown,2))+sum((a[j] if z[r]<a[u] else 0)+min(z[r],a[u]) for r,j in enumerate(known) for u in unknown)
    return sum(terms),want

if __name__=='__main__':
    rng=Random(1177)
    for _ in range(6000):
        n=rng.randrange(1,30)
        a=[rng.choice((1,2,3,100,1000)) for j in range(n)]
        y=[rng.choice((0,1,3,10,100,1000)) for j in range(n)]
        K=set(rng.sample(range(n),rng.randrange(n+1)))
        a1,b1=exact_events(a,y,K,rng.choice([F(1),F(51,50),F(101,100)]))
        assert a1==b1,(a,y,K,a1,b1)
    print('event completion vs pair decomposition exact:',6000,flush=True)
