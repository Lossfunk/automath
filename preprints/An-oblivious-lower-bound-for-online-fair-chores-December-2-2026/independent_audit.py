"""Exact small checks; no dependency of the Lean proof."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

def all_tuples(s):
    return list(product(range(s*s), repeat=s))

def eligible(d):
    return set(d) if len(set(d)) == len(d) else set(range(len(d)))

def violation(s, alpha, d, first, last):
    load = Counter(first + (last,))
    return any(load[i] - 1 > alpha*(Fraction(1,s) + Fraction(i in eligible(d),s))
               for i in range(s*s))

for s in (2, 3):
    choices = all_tuples(s)
    for p in choices:
        for a in eligible(p):
            assert violation(s, Fraction(2*s-1,4), p, p, a)
    for d in choices:
        chosen = eligible(d)
        p = tuple(i for i in range(s*s) if i not in chosen)[:s]
        assert len(p) == s
        assert not violation(s, 1, d, p, min(chosen))
    print(s, 'verified all', len(choices), 'possible prefix snapshots and offline inputs')

# Explicit adaptive selections, including dependence on every previous draw.
N, n = 4, 6
seen = Counter()
for word in product(range(N), repeat=n):
    count, h = 0, ()
    for d in word:
        selected = sum((j+1)*q for j,q in enumerate(h)) % N
        count += int(d == selected)
        h = (d,) + h
    seen[count] += 1
assert dict(seen) == {j: comb(n,j)*(N-1)**(n-j) for j in range(n+1)}
print('adaptive capture histogram', sorted(seen.items()))
