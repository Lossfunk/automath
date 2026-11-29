"""Independent numerical sanity checks; proofs do not rely on these."""
from collections import Counter
from math import log
from random import Random
r=Random(60127)

def g(a,p):
    return log(1/p)**a if p else 0

def leaf(a,w,x):
    return x * log(w/x)**a if x else 0

N=0
for a in (0.10,0.25,0.5,0.75,0.95):
    for z in range(1500):
        n=r.randrange(2,80); number=r.randrange(2,8)
        masses=[[r.randrange(0,300) if r.random()<0.6 else 0 for _ in range(n)] for _ in range(number)]
        sizes=[sum(row) for row in masses]; total=sum(sizes)
        if not total: continue
        probs=[sum(row[i] for row in masses)/total for i in range(n)]
        w=[s/total for s in sizes]
        tau=r.choice([0.005,0.01,0.025,0.05,0.1,0.3,0.8])
        H=sum(x*log(1/x) for x in w if x)
        rare=0
        for i,p in enumerate(probs):
            gain=p*g(a,p)-sum(leaf(a,v,row[i]/total) for v,row in zip(w,masses))
            assert gain >= -1e-12
            if p<=tau: rare+=gain
        assert rare <= H*log(1/tau)**(a-1) + 1e-12
        N+=1
print(f"{N} random split tables passed nonnegative gain and rare-tail checks, for two to seven sides.")

def test_gap(a,d,dist):
    x=[r.choice([0,1]) for _ in range(8*d)]
    y=x.copy()
    for i in r.sample(range(8*d),dist):y[i]^=1
    b0=[("b",i,c) for i,c in enumerate(x)] + [("q",i) for i in range(7*d)]
    bs=[("d",i) for i in range(7*d)]
    b1=[("b",i,c) for i,c in enumerate(y)] + bs
    b2=bs + [("z",i) for i in range(8*d)]
    def L(xs):
        return sum(c/(45*d)*log(len(xs)/c)**a for c in Counter(xs).values())
    lhs=L(b0)+L(b1+b2)-L(b0+b1)-L(b2)
    A=log(30*d)**a-log(15*d)**a
    rhs=2*(d-dist)/(45*d)*A
    assert abs(lhs-rhs)<2e-11, (a,d,dist,lhs,rhs)

for a in (0.1,0.25,0.5,0.75,0.95):
    for d in (1,3,12,50,200):
        for dist in (0,d,2*d,5*d,8*d):test_gap(a,d,dist)
print("125 direct constructed-stream checks of the exact lower-bound split gap passed.")
