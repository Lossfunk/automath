from fractions import Fraction as Q
from itertools import product

def audit():
    probes = list(product(range(2), repeat=2))
    reports = list(product(range(2), repeat=2))
    pairs = 0
    grid = 0
    values = {Q(k,n) for n in range(2,15) for k in range(1,n+1)}
    for e in sorted(values):
        a = (2-e)**2
        s = (2+e)/2
        if e <= Q(2,3):
            support = [(0,0),(0,e),(e,0),(s/2,s/2),(1,s-1),(s-1,1),(1,1)]
            w = [a*a,-(e+2)*a,-(e+2)*a,16*e*(2-3*e),4*e*e*(e+2),4*e*e*(e+2),-e*(e+2)*a]
            width = a/(2+e)**2
            poly = lambda x,y: 2*(2*(x+y)-2-e)**2-a
            bound = a
        else:
            d = 1-e
            support = [(0,0),(0,e),(e,0),(1,d),(d,1),(1,1)]
            w = [d,-Q(1,2),-Q(1,2),Q(1,2),Q(1,2),-d]
            width = d/(2-e)
            poly = lambda x,y: e*e*(3-e)+2*e*(e-2)*(x+y)+2*d*(x*x+y*y)-2*(3*e*e-6*e+2)*x*y
            bound = e*e*d
        assert sum(w)==0
        mass=sum(max(0,c) for c in w)
        assert mass>0 and w[0]/mass==width
        for x,y in support:
            assert 0<=x<=1 and 0<=y<=1 and ((x,y)==(0,0) or max(x,y)>=e)
        for inds, bits in product(probes,reports):
            L=lambda p: (p[inds[0]] if bits[0] else 1-p[inds[0]])*(p[inds[1]] if bits[1] else 1-p[inds[1]])
            assert sum(c*L(p) for p,c in zip(support,w))==0
            pairs += 1
        coords = sorted({Q(i,16) for i in range(17)}|{e})
        for x,y in product(coords,repeat=2):
            if max(x,y)>=e:
                assert abs(poly(x,y))<=bound
                grid+=1
        assert e==1 or width < 1-e
    print(f"{len(values)} gap levels; {pairs} exact transcript checks; {grid} exact polynomial checks")
if __name__ == "__main__":
    audit()
