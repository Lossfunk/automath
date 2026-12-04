"""Exact unweighted undirected counts, including parallel edges."""
from collections import deque
from itertools import chain
import networkx as nx
import numpy as np
from scipy import sparse
from flint import fmpq, fmpz, fmpz_mat

def lap(n,edges):
    # Remove final row/column; if n=1 the empty determinant counts one.
    q=n-1
    d=fmpz_mat(q,q)
    deg=[0]*n
    for a,b in edges:
        deg[a]+=1
        deg[b]+=1
        if a<q and b<q:
            d[a,b]-=1
            d[b,a]-=1
    for i in range(q): d[i,i]=deg[i]
    return d.det()

def series(n,edges,limit=2):
    """Exact degree <=2 Schur elimination, an optimized primal comparator."""
    adj=[{} for _ in range(n)]
    zero=fmpq(0)
    for a,b in edges:
        w=adj[a].get(b,zero)+1
        adj[a][b]=adj[b][a]=w
    work=deque(i for i in range(n-1) if len(adj[i])<=limit)
    removed=set()
    fact=fmpq(1)
    while work:
        v=work.popleft()
        if v in removed or len(adj[v])>limit: continue
        ns=list(adj[v])
        if not ns: return fmpz(0)
        if len(ns)==1:
            a,=ns
            fact*=adj[v][a]
            del adj[a][v]
            if a!=n-1 and len(adj[a])<=limit: work.append(a)
        elif len(ns)==2:
            a,b=ns
            x,y=adj[v][a],adj[v][b]
            fact*=x+y
            w=adj[a].get(b,zero)+x*y/(x+y)
            del adj[a][v]; del adj[b][v]
            adj[a][b]=adj[b][a]=w
            for u in (a,b):
                if u!=n-1 and len(adj[u])<=limit: work.append(u)
        else:
            ws=[adj[v][u] for u in ns]
            pivot=sum(ws,zero)
            fact*=pivot
            for u in ns: del adj[u][v]
            for i,a in enumerate(ns):
                for j,b in enumerate(ns[i+1:],i+1):
                    w=adj[a].get(b,zero)+ws[i]*ws[j]/pivot
                    adj[a][b]=adj[b][a]=w
            for u in ns:
                if u!=n-1 and len(adj[u])<=limit: work.append(u)
        removed.add(v)
        adj[v].clear()
    keep=[i for i in range(n-1) if i not in removed]
    ix={v:i for i,v in enumerate(keep)}
    q=len(keep)
    # Clear denominators row-wise, run the same integer determinant engine.
    from math import lcm
    d=fmpz_mat(q,q)
    scale=fmpz(1)
    for i,v in enumerate(keep):
        den=lcm(*(int(w.denominator) for w in adj[v].values()))
        scale*=den
        deg=fmpz(0)
        for u,w in adj[v].items():
            x=w.numerator*(den//int(w.denominator))
            if u in ix: d[i,ix[u]]=-x
            deg+=x
        d[i,i]=deg
    value=fact*d.det()/scale
    assert value.denominator==1
    return value.numerator

def tree(n,edges):
    adj=[[] for _ in range(n)]
    for i,(a,b) in enumerate(edges):
        adj[a].append((b,i)); adj[b].append((a,i))
    par=[-1]*n; par[0]=0
    depth=[0]*n
    chosen=set()
    q=deque([0])
    while q:
        v=q.popleft()
        for w,i in adj[v]:
            if par[w]>=0: continue
            par[w]=v
            depth[w]=depth[v]+1
            chosen.add(i)
            q.append(w)
    assert len(chosen)==n-1
    chord=[edge for i,edge in enumerate(edges) if i not in chosen]
    return par,depth,chord

def gram_paths(par,depth,chord):
    r=len(chord)
    ii,jj,ww=[],[],[]
    for k,(u,v) in enumerate(chord):
        while u!=v:
            if depth[u]>=depth[v]:
                ii.append(u-1); jj.append(k); ww.append(1)
                u=par[u]
            else:
                ii.append(v-1); jj.append(k); ww.append(-1)
                v=par[v]
    bands=sparse.csr_matrix((np.array(ww,dtype=np.int64),(ii,jj)),shape=(len(par)-1,r))
    return (bands.T@bands).toarray()

def gram_dist(par,depth,chord):
    # NumPy binary LCA; chunk pairs to avoid allocating a stack of r by r arrays.
    u0,v0=np.array(chord,dtype=np.int64).T
    d=np.array(depth,dtype=np.int64)
    parents=[np.array(par,dtype=np.int64)]
    for _ in range(1,max(depth).bit_length()):
        parents.append(parents[-1][parents[-1]])
    def dist(a,b):
        da,db=d[a],d[b]
        delta=np.abs(da-db)
        x0=np.where(da>=db,a,b)
        y0=np.where(da>=db,b,a)
        for k,v in enumerate(parents): x0=np.where((delta>>k)&1,v[x0],x0)
        for v in parents[::-1]:
            a1,b1=v[x0],v[y0]
            neq=a1!=b1
            x0=np.where(neq,a1,x0)
            y0=np.where(neq,b1,y0)
        return da+db-2*d[np.where(x0==y0,x0,parents[0][x0])]
    r=len(chord)
    ans=np.empty((r,r),dtype=np.int64)
    for i in range(0,r,32):
        u,v=u0[i:i+32,None],v0[i:i+32,None]
        ans[i:i+32]=(dist(u,v0)+dist(v,u0)-dist(u,u0)-dist(v,v0))//2
    return ans

def mesh(n,edges,method):
    r=len(edges)-n+1
    if r==0: return fmpz(1)
    args=tree(n,edges)
    gram=method(*args)
    gram.flat[::r+1]+=1
    return fmpz_mat(r,r,gram.ravel().tolist()).det()

def blocks(nodes,edges):
    simple=nx.Graph()
    simple.add_nodes_from(nodes)
    mult={}
    for a,b in edges:
        if a==b: continue
        simple.add_edge(a,b)
        k=min(a,b),max(a,b)
        mult[k]=mult.get(k,0)+1
    if not nx.is_connected(simple): return None
    ret=[]
    for block in nx.biconnected_component_edges(simple):
        v=sorted(set(chain.from_iterable(block)))
        index={a:i for i,a in enumerate(v)}
        e=[(index[a],index[b]) for a,b in block for _ in range(mult[min(a,b),max(a,b)])]
        # The only trivial blocks are single bridges; their multiplier is one.
        if len(e)>1: ret.append((len(v),e))
    return ret

def count(nodes,edges,method):
    bs=blocks(nodes,edges)
    if bs is None: return fmpz(0)
    out=fmpz(1)
    for n,es in bs:
        if method=='lap': cur=lap(n,es)
        elif method=='series': cur=series(n,es)
        elif method=='star3': cur=series(n,es,3)
        elif method=='dist': cur=mesh(n,es,gram_dist)
        elif method=='paths': cur=mesh(n,es,gram_paths)
        elif method=='hybrid':
            cur=mesh(n,es,gram_paths) if len(es)-n+1 < n-1 else lap(n,es)
        else: raise ValueError(method)
        out*=cur
    return out
