from fractions import Fraction as F
from itertools import product

cases = 0
for K in range(1,91):
    for k in range(1,101):
        e = F(k,100)
        if K % 2 == 0 and e > F(K,K+1):
            continue
        t, m, h = (1+e)/2, (K+e)/2, K//2
        lo = [t] + [F(1,2)]*(K-1)
        hi = [F(1)]*h + [t if K % 2 else e/2] + [F(0)]*(K-h-1)
        theta = e if K % 2 else (K-1)*e/(K-2*e)
        ql, qh = sum(r*r for r in lo), sum(r*r for r in hi)
        assert e <= max(lo) and e <= max(hi)
        assert sum(lo) == sum(hi) == m and 0 <= theta <= 1
        assert (1-theta)*ql+theta*qh == m*t
        w, a, b = 4*e*K/(K+e)**2, F(K)/(K+e), e/(K+e)
        assert w*m == a*e+b*K and w*m*m == a*e**2+b*K**2 and w*m*t == a*e**2+b*K
        assert 1-w == ((K-e)/(K+e))**2
        cases += 1

for i,j,k in product(range(3),repeat=3):
    law = []
    for parity in [0,1]:
        counts = [0]*4
        for r in product(range(2),repeat=3):
            if sum(r) % 2 == parity:
                counts[2*r[i]+r[k if r[i] else j]] += 1
        law.append(counts)
    assert law[0] == law[1]
print(f"{cases} exact rational parameter cases; 27 exact binary adaptive policy laws.")
