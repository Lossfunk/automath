#!/usr/bin/env python3
"""Exact finite coefficient audit, omitting the common factor 2/pi."""
from collections import defaultdict
from fractions import Fraction

def grouped(beta, last, v, p):
    poles = defaultdict(Fraction)
    for n in range(1,last+1):
        weight = Fraction(1,n**v)
        for j in range(n):
            poles[(j+beta)/n] += weight
    merged = sum(w**p for w in poles.values())
    separated = sum(Fraction(1,n**(v*p-1)) for n in range(1,last+1))
    return merged, separated, len(poles)

for beta in [Fraction(0),Fraction(1,2),Fraction(3,7),Fraction(9,11)]:
    # s=3, t=1. No dependence on collisions, evaluated exactly.
    c, sep, poles = grouped(beta,48,4,1)
    assert c==sep
    # s=5/2, t=1/2. Coincident n=1 and n=1+B alone give the
    # uniform gain 2/(1+B)^3, before multiplying by 2/pi.
    c, sep, poles = grouped(beta,48,3,2)
    assert c-sep >= Fraction(2,(1+beta.denominator)**3)>0
    print(f'phase {str(beta):>4}: t=1 exact tie; t=1/2 positive gap {float(c-sep):.9g}')
