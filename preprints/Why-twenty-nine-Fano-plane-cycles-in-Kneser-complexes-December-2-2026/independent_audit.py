from collections import Counter
from itertools import combinations, permutations, product

base=((0,1,2),(0,3,4),(1,3,5),(2,4,5),(2,3,6),(1,4,6),(0,5,6))
opposite=((4,5,6),(1,5,6),(0,4,6),(1,3,6),(1,4,5),(0,3,5),(1,3,4))
triple=list(combinations(range(7),3))
pair=list(combinations(range(7),2))
mask={t:sum(1<<pair.index(e) for e in combinations(t,2)) for t in triple}

def exact_systems(rem=2**21-1, picked=()):
    if not rem:
        yield tuple(sorted(picked))
        return
    bit=rem & -rem
    for t in triple:
        a=mask[t]
        if a&bit and rem&a==a:
            yield from exact_systems(rem^a,picked+(t,))

def ren(t,p): return tuple(sorted(p[i] for i in t))
def family(s,p): return tuple(sorted(ren(t,p) for t in s))
root=family(base,range(7)); other=family(base,(1,0,2,3,4,5,6))
neighbors={}
for p in permutations(range(7)):
    a,b=family(base,p),family(other,p)
    neighbors.setdefault(a,{})[b]=p
planes=set(exact_systems()); assert len(planes)==30 and planes==set(neighbors)
bfs=[root]; visited={root}; tree=[]
for a in bfs:
    for b,p in sorted(neighbors[a].items()):
        if b not in visited:
            visited.add(b); bfs.append(b); tree.append((a,b,p))
assert visited==planes and len(tree)==29
for plane in planes:
    for k in range(4):
        for ss in combinations(range(7),k):
            if all(set(ss).intersection(t) for t in plane):
                assert ss in plane

terms=boundary_terms=0
for a,b,p in tree:
    marked=Counter(); boundary=Counter()
    for bits in product(range(2),repeat=7):
        ordered=[ren((base,opposite)[flag][i],p) for i,flag in enumerate(bits)]
        assert len(set(ordered))==7
        assert all(set(x).intersection(y) for x,y in combinations(ordered,2))
        inv=sum(x>y for x,y in combinations(ordered,2))
        sign=(-1)**(sum(bits)+inv)
        s=tuple(sorted(ordered)); terms+=1
        if s in planes: marked[s]+=sign
        for k in range(7):
            boundary[s[:k]+s[k+1:]]+=sign*(-1)**k
            boundary_terms+=1
    assert set(marked)=={a,b} and all(abs(w)==1 for w in marked.values())
    assert set(boundary.values())=={0}
print(f'{len(planes)} Steiner systems; {len(tree)} actual paired cycles; '
      f'{terms} cycle terms; {boundary_terms} signed deletions. Exact.')
