from itertools import combinations,product
import re
from pathlib import Path
supp=list(combinations(range(7),3))
def gauge(a):return sum(x-i for i,x in enumerate(a))%2
def ns(i):
    a=supp[i]; c=sorted(set(range(7))-set(a))
    return [supp.index(tuple(x for x in c if x!=s)) for s in c]
V=[[(1,0,0,0),(0,1,0,0)],[(0,0,1,0),(-1,-1,-1,0)],[(0,0,0,1),(1,1,0,-1)],[(-1,0,-1,-1),(0,-1,1,1)]]
T=list(map(int,re.search(r'def masks : List Nat := \[([^\]]*)',Path('ExactFullLabels.lean').read_text())[1].split(', ')))
raw={int(s):{int(i):int(v) for i,v in re.findall(r'\((\d+),(-?\d+)\)',l)} for s,l in re.findall(r'm = (\d+) then \[([^\]]*)',Path('ExactFullColumns.lean').read_text())}
want={}
for a in range(35):
 for i,b in enumerate(ns(a)):
    j=ns(b).index(a)
    assert (i%2==j%2)==(gauge(supp[a])!=gauge(supp[b]))
    if a>b: continue
    for d,e in product(range(2),repeat=2):
        x,y=2*a+d,2*b+e
        m=T[x]|T[y]
        w={4*x+k:v for k,v in enumerate(V[i][e]) if v}
        w.update({4*y+k:-v for k,v in enumerate(V[j][d]) if v})
        assert m not in want
        want[m]=w
assert raw.keys()==want.keys(), (len(raw),len(want))
for m in want:
    w=want[m]
    assert raw[m] in (w,{i:-v for i,v in w.items()}),(m,raw[m],w)
N=[ns(i) for i in range(35)]
reachable={0}
path=[]
while len(reachable)<35:
    nxt=[(s,t,u) for s in sorted(reachable) for t in N[s] for u in N[t] if u not in reachable]
    assert nxt
    s,t,u=min(nxt)
    reachable.add(u)
    path.append((s,t,u))
print("Checked", len(raw), "nonzero columns up to sign and", len(path), "even-reach steps.")
