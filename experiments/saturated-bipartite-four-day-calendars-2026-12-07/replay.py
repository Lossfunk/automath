"""Exact deadline-{2,4} bipartite scheduling under fast-end saturation."""
from collections import Counter, defaultdict, deque
from itertools import product
from random import Random
from time import perf_counter

def circulation(arcs):
    """Recover an integral lower/upper bounded circulation, or None."""
    cap = defaultdict(dict)
    balance = Counter()
    for u,v,lo,hi in arcs:
        assert 0 <= lo <= hi and v not in cap[u]
        cap[u][v],cap[v][u] = hi-lo,0
        balance[u]-=lo; balance[v]+=lo
    a,b = object(),object()
    supply=0
    for u,n in balance.items():
        if n>0:
            cap[a][u],cap[u][a]=n,0
            supply+=n
        elif n<0:
            cap[u][b],cap[b][u]=-n,0
    while supply:
        parent={a:None}
        queue=deque([a])
        while queue and b not in parent:
            u=queue.popleft()
            for v,n in cap[u].items():
                if n and v not in parent: parent[v]=u;queue.append(v)
        if b not in parent: return None
        path=[];v=b; push=supply
        while v is not a:
            u=parent[v];path.append((u,v));push=min(push,cap[u][v]);v=u
        for u,v in path: cap[u][v]-=push;cap[v][u]+=push
        supply-=push
    return {(u,v): hi-cap[u][v] for u,v,lo,hi in arcs}

def adjacency(edges):
    inc=defaultdict(list)
    for i,(u,v,t) in enumerate(edges):
        assert u[0]==0 and v[0]==1 and t in (2,4)
        inc[u].append(i);inc[v].append(i)
    return inc

def eligible(edges,inc):
    return all((s:=sum(4//edges[i][2] for i in ix))<=4
               and (s==4 or all(edges[i][2]==4 for i in ix)) for ix in inc.values())

def solve(edges):
    inc=adjacency(edges)
    if len({e[:2] for e in edges}) != len(edges): raise ValueError("simple graph required")
    if not eligible(edges,inc): raise ValueError("outside saturation promise")
    fast={u:[i for i in ix if edges[i][2]==2] for u,ix in inc.items()}
    rel=defaultdict(list)
    def link(i,j,p):
        rel[i].append((j,p));rel[j].append((i,p))
    for ix in fast.values():
        if len(ix)==2: link(*ix,1)
    forced={};free=[]
    for i,(u,v,t) in enumerate(edges):
        if t==2: continue
        parents=fast[u]+fast[v]
        if parents:
            forced[i]=parents[0]
            if len(parents)==2: link(*parents,0)
        else: free.append(i)
    phase={};comp={}
    for i,(u,v,t) in enumerate(edges):
        if t!=2 or i in phase: continue
        phase[i]=0;comp[i]=i;q=[i]
        for j in q:
            for k,p in rel[j]:
                target=phase[j]^p
                if k in phase:
                    if phase[k]!=target: return None
                else: phase[k]=target;comp[k]=i;q.append(k)
    relevant=sorted({comp[forced[i]] for u,ix in inc.items() if not fast[u] and len(ix)>=3 for i in ix if i in forced})
    for signs in product((0,1),repeat=len(relevant)):
        flip=dict(zip(relevant,signs))
        p={i:x^flip.get(comp[i],0) for i,x in phase.items()}
        p.update({i:1-p[j] for i,j in forced.items()})
        a,b=("a",),("b",);arcs=[(b,a,0,len(free))]
        for u,ix in inc.items():
            e=sum(i in forced and p[i]==0 for i in ix)
            o=sum(i in forced and p[i]==1 for i in ix)
            d=sum(edges[i][2]==4 and i not in forced for i in ix)
            L,H=max(0,d+o-2),min(d,2-e)
            if o>2 or L>H: break
            arcs.append((a,u,L,H) if u[0]==0 else (u,b,L,H))
        else:
            arcs.extend((edges[i][0],edges[i][1],0,1) for i in free)
            f=circulation(arcs)
            if f is None: continue
            p.update({i:1-f[edges[i][:2]] for i in free})
            # Alternate the two slots of each slow parity path/even cycle.
            slot={}
            for i,(u,v,t) in enumerate(edges):
                if t==2 or i in slot: continue
                slot[i]=0;q=[i]
                for j in q:
                    for w in edges[j][:2]:
                        for h in inc[w]:
                            if h==j or edges[h][2]==2 or p[h]!=p[j]:continue
                            if h in slot: assert slot[h]==1-slot[j]
                            else: slot[h]=1-slot[j];q.append(h)
            return [(p[i],p[i]+2) if t==2 else (p[i]+2*slot[i],) for i,(u,v,t) in enumerate(edges)]
    return None

def brute(edges):
    masks = defaultdict(int)
    def visit(i):
        if i==len(edges): return True
        u,v,t=edges[i]
        for m in ((5,10) if t==2 else (1,2,4,8)):
            if not m&(masks[u]|masks[v]):
                masks[u]^=m;masks[v]^=m
                ok=visit(i+1)
                masks[u]^=m;masks[v]^=m
                if ok:return True
        return False
    return visit(0)

def check(edges,schedule):
    used=set()
    for (u,v,t),slots in zip(edges,schedule):
        assert slots in (((0,2),(1,3)) if t==2 else ((0,),(1,),(2,),(3,)))
        for day in slots:
            assert (u,day) not in used and (v,day) not in used
            used.update(((u,day),(v,day)))

def fixtures(n,labels):
    return [((0,a),(1,b),i) for (a,b),i in zip(product(range(n),repeat=2),labels) if i]

if __name__=="__main__":
    rng=Random(20261207)
    for n in (3,4,5):
        feasible=infeasible=0
        times=[0.,0.]
        labels=product((0,2,4),repeat=9) if n==3 else (rng.choices((0,2,4),weights=(63,8,29),k=n*n) for _ in range(10000))
        for xs in labels:
            E=fixtures(n,xs)
            if not eligible(E,adjacency(E)): continue
            t=perf_counter();S=solve(E);times[0]+=perf_counter()-t
            t=perf_counter();B=brute(E);times[1]+=perf_counter()-t
            assert (S is not None)==B
            if B:check(E,S);feasible+=1
            else:infeasible+=1
        print(n,feasible,infeasible,[round(t,4) for t in times])
