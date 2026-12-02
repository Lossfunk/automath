"""Independent exact propagation of (state, accumulated score) measures."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

def path_mom(P, initial, potential, signs):
    d = {(x, Q(0)): p for x, p in enumerate(initial) if p}
    for a in signs:
        out = defaultdict(Q)
        for (x, score), w in d.items():
            for y, p in enumerate(P[x]):
                if p:
                    out[y, score + a * (potential[y] - potential[x])] += w*p
        d = out
    assert sum(d.values()) == 1
    u = sum(w*x for (_, x), w in d.items())
    return sum(w*x*x for (_, x), w in d.items()) - u*u

def matrix_from_edges(k, edges):
    C = [[Q(0) for _ in range(k)] for _ in range(k)]
    for i, j, c in edges:
        C[i][j] += c
        C[j][i] += c
    d = [sum(r) for r in C]
    return [[x / s for x in r] for r, s in zip(C, d)], [s/sum(d) for s in d]

def check(P, initial, f, n):
    calc = lambda s: path_mom(P, initial, f, s)
    star = calc([(-1)**i for i in range(n)])
    flat = calc([1]*n)
    one = calc([1])
    scores = [calc(x) for x in product([1, -1], repeat=n)]
    assert max(scores) == star
    assert star + flat == 2*n*one
    return star, flat

for m in (1, 2, 3):
    P, pi = matrix_from_edges(2*m+1, [(i,i+1,Q(1)) for i in range(2*m)])
    for n in (2, 4, 6):
        print('reflection', m, n, check(P, pi, range(2*m+1), n))

# A weighted three-armed star with an intermediate vertex on each arm.
C = [[1,2,3], [1,0,0], [0,2,0], [0,0,3]]
P, pi = matrix_from_edges(7, [(i,4+j,Q(c)) for i, r in enumerate(C) for j,c in enumerate(r) if c])
u = [Q(0),Q(2),Q(-2),Q(4)]
f = u+[sum(P[4+j][i]*u[i] for i in range(4)) for j in range(3)]
for n in (3, 5, 7):
    print('subdivided weighted star', n, check(P, pi, f, n))

P, pi = matrix_from_edges(5, [(i,i+1,Q(1)) for i in range(4)])
b = [Q(0),Q(0),Q(1),Q(0),Q(0)]
alt = path_mom(P,b,range(5),[1,-1,1])
other = path_mom(P,b,range(5),[1,1,-1])
assert other > alt
print('balanced-start non-extension', alt, other)
