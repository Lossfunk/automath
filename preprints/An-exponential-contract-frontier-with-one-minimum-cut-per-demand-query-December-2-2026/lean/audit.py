"""Independent exact check of contractual utility and true undirected cuts."""
from fractions import Fraction
from itertools import product

def model(n):
    w = c = ()
    a = ()
    for _ in range(n):
        s = 2 * sum(c)
        C = 12 * s + 6
        b = (0,) + tuple(2 * u for u in c)
        a = (b,) + tuple((2 * u,) + row for u, row in zip(c, a))
        w = (5 * C // 2,) + tuple(v + 4 * u for v, u in zip(w, c))
        c = (C,) + tuple(3 * u for u in c)
    return w, c, a

def choices(n): return tuple(product((0,1), repeat=n))
def dial(x):
    if not x: return Fraction(5,2)
    return (dial(x[1:]) + (4 if x[0] else 6)) / 3

def audit(n):
    w,c,a = model(n)
    z = choices(n)
    d = {}
    allreward = 2*sum(w) + sum(map(sum,a))
    shift2 = sum(map(sum,a))
    for x in z:
        for y in z:
            reward = sum(v*(i+j) for v,i,j in zip(w,x,y))
            reward += sum(v*(x[i] or y[j]) for i,row in enumerate(a) for j,v in enumerate(row))
            cost = sum(v*(i+j) for v,i,j in zip(c,x,y))
            assert 0 <= reward <= allreward
            d[x,y] = reward, cost
    for x in z:
        t = dial(x)
        r,e = d[x,x]
        assert 2 <= t <= 3
        num, den = t.numerator, t.denominator
        score = den*r-num*e
        for pair,(res,exp) in d.items():
            assert pair==(x,x) or den*res-num*exp < score
            lx, ry = pair
            left = tuple(1-u for u in lx)
            right = ry
            cut2 = sum(2*(den*p*(l+1-r) + num*u*(1-l+r)) for p,u,l,r in zip(w,c,left,right))
            cut2 += den*sum(v*((left[i]!=right[j])+left[i]+1-right[j])
                for i,row in enumerate(a) for j,v in enumerate(row))
            assert cut2 == 2*(den*(allreward-res)+num*exp)+den*shift2
    assert 2*(2*sum(c))+1 <= 27**n
    assert allreward <= 3*27**n
    print(n,len(z),len(d),max(c,default=0),flush=True)
if __name__=='__main__':
    for n in range(6): audit(n)
