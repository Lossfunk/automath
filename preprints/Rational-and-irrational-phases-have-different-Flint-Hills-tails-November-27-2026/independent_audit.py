#!/usr/bin/env python3
"""Checks grouped finite coefficients independently of the Lean construction."""
from collections import defaultdict
from fractions import Fraction
from math import fsum, pi, sqrt

def zeta(p, n=200_000):
    partial = fsum(k**(-p) for k in range(1,n+1))
    low = partial + (n+1)**(1-p)/(p-1)
    high = partial + n**(1-p)/(p-1)
    return (low+high)/2

def finite_constant(beta, n=250):
    coeffs = defaultdict(float)
    for k in range(1,n+1):
        weight = k**-5
        for j in range(k):
            a = (j+beta)/k
            coeffs[a] += weight
    return (2/pi)*fsum(sqrt(w) for w in coeffs.values()), len(coeffs)

Cirr = (2/pi)*zeta(1.5)
Czero = Cirr*sqrt(zeta(5))/zeta(2.5)
# At phase 1/2, pole classes use odd positive k and denominators 2|q.
# sum_{2|q} phi(q)/q^w has proportion 1/(2^w-1) of its full Euler series.
Chalf = Cirr*sqrt((2**5-1)*zeta(5))/((2**2.5-1)*zeta(2.5))
print(f'At s=3, t=2: C0={Czero:.8f}, C1/2={Chalf:.8f}, Cirr={Cirr:.8f}')
print(f'Ratio Cirr/C0={Cirr/Czero:.8f}')
assert .31 < Cirr/Czero-1 < .33
assert Czero < Chalf < Cirr
for beta,limit in [(Fraction(0),Czero),(Fraction(1,2),Chalf)]:
    finite, poles = finite_constant(beta)
    # Remaining isolated weights bound the missing coefficient from above.
    remainder_bound = (4/pi)/sqrt(250)
    assert 0 < limit-finite < remainder_bound
    print(f'phase {beta}: {poles} poles through n=250, finite constant {finite:.8f}')
symbolic = {(Fraction(j,n), Fraction(1,n)) for n in range(1,101) for j in range(n)}
assert len(symbolic) == 5050
