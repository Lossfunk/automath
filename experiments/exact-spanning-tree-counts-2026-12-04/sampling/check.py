"""Exhaust chosen prefix counts against explicit weighted trees."""
from itertools import permutations,product
from math import prod
from sample import exact_mass,reduced,oracle

def check(n,es):
    mass=oracle(n,es)
    checked=0
    for p in permutations(range(len(es))):
        for k in range(len(p)+1):
            past,future=p[:k],p[k:]
            for bits in product([0,1],repeat=k):
                yes=frozenset(v for v,b in zip(past,bits) if b)
                no=frozenset(past)-yes
                ref=sum(w for ids,w in mass.items() if yes<=ids and not ids&no)
                g=reduced(n,es,yes,future)
                actual=prod(es[e][2] for e in yes)*exact_mass(g)
                assert actual==ref,(p,k,yes,actual,ref)
                checked+=1
    return checked
if __name__=='__main__':
    triangle=[(0,1,1),(0,2,1),(1,2,2)]
    k4=[(0,1,1),(0,2,3),(0,3,2),(1,2,2),(1,3,1),(2,3,3)]
    results=[]
    for n,es in [(3,triangle),(4,k4)]:
        for s in (1,2**600):
            results.append(check(n,[(a,b,w*s) for a,b,w in es]))
    print('prefixes',results,'total',sum(results))
