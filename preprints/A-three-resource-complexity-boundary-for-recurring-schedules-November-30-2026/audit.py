"""Independent finite audit of the published reduction with padded port paths."""
from itertools import combinations
import pathlib, re
source = (pathlib.Path(__file__).parent/'lean'/'GadgetData.lean')
if not source.exists():
    source = pathlib.Path(__file__).with_name('GadgetData.lean')
text=source.read_text()
edges=[tuple(map(int,m)) for m in re.findall(r'\((\d+),(\d+)\)',text.split('def hEdges')[0])]
labels=[set(map(int,m.split(','))) for m in re.findall(
    r'\[(\d+,\d+,\d+,\d+)\]',text.split('def labList')[1])]
preset=[int(x) for x in re.search(r'#\[([0-2,]+)\]',text).group(1).split(',')]
assert len(labels)==25 and len(edges)==47
assert labels[0].isdisjoint(labels[4])
assert all(labels[a].isdisjoint(labels[b]) and preset[a]!=preset[b] for a,b in edges)
assert preset[0]==preset[4]

def find_coloring(n,edges):
    adj=[set() for _ in range(n)]
    for a,b in edges:adj[a].add(b);adj[b].add(a)
    color={}
    def solve():
        if len(color)==n:return color.copy()
        dom={a:set(range(3))-{color[b] for b in adj[a] if b in color}
             for a in range(n) if a not in color}
        a=min(dom,key=lambda v:(len(dom[v]),-len(adj[v]),v))
        for c in sorted(dom[a]):
            color[a]=c
            r=solve()
            if r is not None:return r
            del color[a]
        return None
    return solve()
assert find_coloring(25, edges+[(0,4)]) is None
assert find_coloring(25, edges) is not None

def check(n,E):
    m=len(E); N=n+25*m; P=N+2
    def emb(e,i):return E[e][0] if i==0 else n+25*e+i
    qe = [(emb(e,i),emb(e,j)) for e in range(m) for i,j in edges]
    qe += [(emb(e,4),b) for e,(_,b) in enumerate(E)]
    tags=[labels[0]]*n+labels*m+[labels[0]]
    def L(v,i):return (v,i,False)
    def S(v,i):return (v,i,True)
    Q=[L(v,i) for v in range(N+1) for i in range(P)]
    Q += [S(v,i) for v in range(N+1) for i in range(P-1)]
    H=[(L(a,b),L(b,a)) for a,b in qe]
    H += [(S(v,i),L(v,j)) for v in range(N+1) for i in range(P-1) for j in [i,i+1]]
    adj={t:set() for t in Q}
    for a,b in H:adj[a].add(b);adj[b].add(a)
    assert all(len(x)<=3 for x in adj.values())
    def cert(t):return set(range(10))-tags[t[0]] if t[2] else tags[t[0]]
    assert all(cert(a).isdisjoint(cert(b)) for a,b in H)
    assert all(len(cert(t))==(6 if t[2] else 4) for t in Q)
    f=find_coloring(n,E)
    if f is not None:
        cc=[f[v] for v in range(n)]
        cc += [(preset[i]+f[a]-1)%3 for a,b in E for i in range(25)]
        cc += [0]
        def days(t):return set(range(3))-{cc[t[0]]} if t[2] else {cc[t[0]]}
        assert all(days(a).isdisjoint(days(b)) for a,b in H)
    else:
        assert n==4 and len(E)==6
    return len(Q),len(H),f is not None

for n in (0,3,4):
    ans=check(n,list(combinations(range(n),2)))
    print(f'K{n}: tasks={ans[0]}, resources={ans[1]}, expected YES={ans[2]}, all local certificates checked')
