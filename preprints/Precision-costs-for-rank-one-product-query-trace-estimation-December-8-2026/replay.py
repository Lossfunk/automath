"""Independent exact arithmetic checks, not empirical floating-point benchmarks."""
from fractions import Fraction as F
from itertools import product
from math import prod

def chart(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def atom(t):
    return [prod(x) for x in product(*(chart(s) for s in t))]
def midpoint_response(u, a):
    x=atom([F(1,2)]*(len(u).bit_length()-1))
    return x,[a*dot(u,x)*z for z in u]

def main():
    count=0
    for q in range(1,5):
        for t in product((F(0),F(1,3),F(1)), repeat=q):
            u=atom(t)
            assert dot(u,u)==1
            for a in (1,2):
                x,y=midpoint_response(u,a)
                assert dot(y,y)/dot(x,y)==a
                count+=1
    print(f"exact one-probe ratios: {count}")
    q=80
    b=53
    overlap=dot(chart(F(0)),chart(F(1,2)))**q
    rho=F(1,2)**b
    assert 0<overlap<rho
    for a in (1,2):
        assert a*overlap<=rho*a
    print(f"fixed midpoint, q={q}, b={b}: nonzero overlap {float(overlap):.3e} < permitted relative norm error {float(rho):.3e}")
    print("The zero vector is therefore a legal reply for traces 1 and 2 on this probe; no floating-point computation was tested.")
if __name__=="__main__":
    main()
