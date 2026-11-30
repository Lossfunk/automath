"""Independent finite checks; not a substitute for the Lean proof."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import log, sqrt, isclose

def phi(p):
    return p * sqrt(log(1/p)) if 0 < p < 1 else 0.

def score(xs):
    return sum(phi(n/len(xs)) for n in Counter(xs).values()) if xs else 0.

def loss(xs, c):
    left = [s for v,s in xs if v <= c]
    right = [s for v,s in xs if v > c]
    return (len(left)*score(left) + len(right)*score(right))/len(xs)

def reservoir_law(xs):
    law = {}
    for t, s in enumerate(xs,1):
        newlaw = Counter({(s,0):Fraction(1,t)})
        for (a,r),p in law.items():
            newlaw[a,r+(s==a)] += p*Fraction(t-1,t)
        law = newlaw
    return law

def weights(xs):
    for (a,r), p in reservoir_law(xs).items():
        yield len(xs)*(phi((r+1)/len(xs))-phi(r/len(xs))), p

max_v_ratio, tests = 0.,0
for n in range(1,8):
    for xs in product(range(3),repeat=n):
        law = reservoir_law(xs)
        direct = Counter((a,xs[j+1:].count(a)) for j,a in enumerate(xs))
        assert {a: p*n for a,p in law.items()} == direct
        assert isclose(sum(v*p for v,p in weights(xs)),score(xs),abs_tol=1e-12)
        ratio = sum(v*v*p for v,p in weights(xs))/(1+2*log(n))
        max_v_ratio = max(ratio,max_v_ratio)
        assert ratio <= 1 + 1e-12
        tests += 1
print(f'{tests} streams: exact reservoir laws, means and moment budget; max ratio {max_v_ratio:.6f}.')

pairs = 0
for d in range(1,6):
    n=2*d
    x=(0,)*n  # by permutation and bit-flip symmetry, all Hamming distances suffice
    for h in range(n+1):
        y=tuple(int(i<h) for i in range(n))
        data = [(0,('xy',i,b)) for i,b in enumerate(x)]
        data += [(0,('alice',j)) for j in range(d)]
        data += [(1,('xy',i,b)) for i,b in enumerate(y)]
        data += [(1,('cal',j)) for j in range(d)]
        data += [(2,('cal',j)) for j in range(d)]
        data += [(2,('fill',j)) for j in range(2*d)]
        assert len(data)==9*d
        expected = 2*(d-h)/(9*d)*(sqrt(log(6*d))-sqrt(log(3*d)))
        assert isclose(loss(data,0)-loss(data,1),expected,abs_tol=1e-12)
        pairs += 1
print(f'{pairs} margin tests through dimension ten, covering each Hamming distance.')
