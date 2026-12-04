"""Independent weighted spanning-tree samplers for tiny, undirected positive integer graphs."""
import math
from collections import defaultdict
from itertools import combinations
from random import Random
import numpy as np

def reduced(n, edges, forced, left):
    parent=list(range(n))
    def find(u):
        while parent[u]!=u:
            u=parent[u]
        return u
    for e in forced:
        a,b,w=edges[e]
        a,b=find(a),find(b)
        if a==b: return None
        parent[a]=b
    index={a:i for i,a in enumerate(sorted({find(i) for i in range(n)}))}
    es=[(index[find(edges[i][0])],index[find(edges[i][1])],edges[i][2]) for i in left]
    return len(index),[(a,b,w) for a,b,w in es if a!=b]

def lap(n,es,value):
    m=[[0]*(n-1) for _ in range(n-1)]
    for a,b,w in es:
        w=value(w)
        if a<n-1: m[a][a]+=w
        if b<n-1: m[b][b]+=w
        if a<n-1 and b<n-1:
            m[a][b]-=w
            m[b][a]-=w
    return m

def bareiss(a):
    """A grounded connected Laplacian is positive definite; no swaps needed."""
    n=len(a)
    if n==0: return 1
    prev=1
    for k in range(n-1):
        piv=a[k][k]
        if piv==0: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                q,r=divmod(piv*a[i][j]-a[i][k]*a[k][j],prev)
                assert r==0
                a[i][j]=q
            a[i][k]=0
        prev=piv
    return a[-1][-1]

def exact_mass(g):
    return 0 if g is None else bareiss(lap(*g,int))

def log_mass(g):
    if g is None: return -math.inf
    n,es=g
    if n==1: return 0.
    if not es: return -math.inf
    scale=max(w for a,b,w in es)
    sign,ld=np.linalg.slogdet(np.asarray(lap(n,es,lambda w:w/scale),dtype=float))
    if sign<=0: return -math.inf
    return ld+(n-1)*math.log(scale)

def exact(n,es,rng,on_choice=None):
    used=[]
    all_ids=list(range(len(es)))
    total=exact_mass(reduced(n,es,used,all_ids))
    if total<=0: raise ValueError("graph must be connected")
    for i,(a,b,w) in enumerate(es):
        if len(used)==n-1: break
        future=all_ids[i+1:]
        rest=exact_mass(reduced(n,es,used+[i],future))
        included=w*rest
        assert 0<=included<=total
        take=rng.randrange(total)<included
        if on_choice: on_choice(i,included,total,take)
        if take:
            used.append(i)
            total=rest
        else: total-=included
    assert len(used)==n-1
    return frozenset(used)

def logdet(n,es,rng):
    used=[]
    ids=list(range(len(es)))
    for i,(a,b,w) in enumerate(es):
        if len(used)==n-1: break
        total=log_mass(reduced(n,es,used,ids[i:]))
        after=log_mass(reduced(n,es,used+[i],ids[i+1:]))
        if not math.isfinite(total): raise ArithmeticError("bad log determinant")
        p=min(1.,math.exp(math.log(w)+after-total))
        if p>0 and rng.random()<p: used.append(i)
    assert len(used)==n-1
    return frozenset(used)

def wilson(n,es,rng):
    """Wilson's loop-erased walk, selecting integer-weight edges exactly."""
    adj=defaultdict(list)
    for i,(a,b,w) in enumerate(es):
        adj[a].append((b,w,i)); adj[b].append((a,w,i))
    totals={a:sum(w for b,w,i in adj[a]) for a in range(n)}
    have={0}
    result=[]
    for a in range(1,n):
        if a in have: continue
        path=[a]
        following=[]
        index={a:0}
        while path[-1] not in have:
            z=rng.randrange(totals[path[-1]])
            for b,w,i in adj[path[-1]]:
                if z<w: break
                z-=w
            if b in index:
                j=index[b]
                for v in path[j+1:]: del index[v]
                del path[j+1:]
                del following[j:]
            else:
                index[b]=len(path)
                path.append(b)
                following.append(i)
        result.extend(following)
        have.update(path)
    return frozenset(result)

def oracle(n,es):
    mass={}
    for ids in combinations(range(len(es)),n-1):
        g=reduced(n,es,ids,[])
        if g is not None and g[0]==1:
            mass[frozenset(ids)]=math.prod(es[i][2] for i in ids)
    return mass
