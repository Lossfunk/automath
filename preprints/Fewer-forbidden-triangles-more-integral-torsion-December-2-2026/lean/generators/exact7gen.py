"""Exact arithmetic audit of two relative homology presentations.
The generated sparse maps are intended as independently checkable certificates."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import re

def load_rules(field):
    txt=Path('LocalData.lean').read_text().split('def '+field+' :')[1].split('def ')[0]
    return {int(i):dict((int(j),int(a)) for j,a in re.findall(r'\((\d+), (-?\d+)\)',v))
            for i,v in re.findall(r'\| (\d+) => \[([^\]]*)\]',txt)}
def load_list(field):
    return list(map(int,re.search(r'def '+field+r' : List Nat := \[([^\]]*)\]',Path('LocalData.lean').read_text())[1].split(', ')))
loc={i:load_list('cells'+str(i)) for i in [1,2,3]}
loc[6]=load_list('forbidden')
p,inc,fill,tree=[load_rules(x) for x in ('project','generators','surfaceFill','treeFill')]
E=[(i,j) for i in range(7) for j in range(7) if i!=j]
L=[(i,j) for i in range(4) for j in range(4) if i!=j]
idx={e:i for i,e in enumerate(E)}
def bits(m): return [i for i in range(m.bit_length()) if (m>>i)&1]
def sign(m,q): return (-1)**sum(1 for y in bits(q) for x in bits(m) if x>y)
def bd(m): return {m^(1<<i):(-1)**j for j,i in enumerate(bits(m))}
def mask(es): return sum(1<<idx[e] for e in es)
def masks(S):
    return tuple(mask(es) for a,b,c in sorted(S)
                 for es in [[(a,b),(b,c),(c,a)],[(a,c),(c,b),(b,a)]])
def add(v,w,k=1):
    for i,a in w.items():
        v[i]=v.get(i,0)+k*a
        if not v[i]: del v[i]
def act(d,v):
    w={}
    for i,a in v.items(): add(w,d(i),a)
    return w

def audit(name, supports):
    T=masks(supports)
    rem=[tuple(i for i in range(7) if i not in {E[k][0] for k in bits(t)}) for t in T]
    def embed(j,q):
        return mask((rem[j][L[k][0]],rem[j][L[k][1]]) for k in bits(q))
    def ext(j,q): return T[j]|embed(j,q)
    atlas={k:{ext(j,q):(j,q) for j in range(len(T)) for q in qs} for k,qs in loc.items()}
    assert all(len(atlas[k])==len(T)*len(loc[k]) for k in (1,2,3))
    selected=set(T)
    def keep(m):
        return any(t&m==t for t in T)
    def rel(m):
        return {r:a for r,a in bd(m).items() if keep(r)}
    atlas[6].update(atlas[3])
    D=atlas[6]
    def transport(j,v,off=1):
        return {ext(j,q):off*sign(T[j],embed(j,q))*a for q,a in v.items()}
    def projection(m):
        j,q=atlas[2][m]; s=sign(T[j],embed(j,q))
        return {4*j+k:s*a for k,a in p.get(q,{}).items()}
    def inclusion(i):
        return transport(i//4,inc[i%4])
    def vert(m):
        j,q=atlas[2][m]
        return transport(j,fill.get(q,{}),-sign(T[j],embed(j,q)))
    def lower(m):
        j,q=atlas[1][m]
        return transport(j,tree.get(q,{}),-sign(T[j],embed(j,q)))
    def compressed(s):
        return act(projection,rel(s))
    for m in atlas[2]:
        w=act(rel,vert(m))
        add(w,act(lower,rel(m)))
        add(w,act(inclusion,projection(m)))
        assert w=={m:1}
        assert vert(m).keys()<=D.keys()
    for i in range(4*len(T)):
        assert act(projection,inclusion(i))=={i:1}
        assert not act(rel,inclusion(i))
    cols={s:compressed(s) for s in D}
    nonzero=[s for s,d in cols.items() if d]
    piv={}
    def clear(v,w):
        for r,(d,c) in piv.items():
            if a:=v.get(r,0):
                assert a%d[r]==0
                a//=d[r]
                add(v,d,-a);add(w,c,-a)
    def pivot(r,v,w,p):
        a=v[r]
        assert abs(a)==p
        if a<0:v={i:-b for i,b in v.items()};w={i:-b for i,b in w.items()}
        piv[r]=v,w
    todo=nonzero
    while True:
        size=len(piv);rest=[]
        for s in todo:
            v=cols[s].copy();w={s:1};clear(v,w)
            if not v: continue
            r=next((r for r,a in v.items() if abs(a)==1),None)
            if r is None:rest.append(s)
            else:pivot(r,v,w,1)
        todo=rest
        if len(piv)==size:break
    units=dict(piv)
    for s in todo:
        v=cols[s].copy();w={s:1};clear(v,w)
        if not v:continue
        assert all(a%2==0 for a in v.values())
        r=next(i for i,a in v.items() if abs(a)==2)
        # Normalize previously identified even columns via row shear as needed.
        # Pivots suppress a coordinate of the order-two block; tails need explicit proofs below.
        pivot(r,v,w,2)
    tors={i:({r:a//2 for r,a in d.items()},c)
          for i,(d,c) in piv.items() if i not in units}
    assert all(act(lambda s:cols[s],c)=={r:2*a for r,a in d.items()}
               for d,c in tors.values())
    def normal(i):
        v={i:1};w={};save=dict(piv);piv.clear();piv.update(units)
        clear(v,w);piv.clear();piv.update(save)
        for r,(d,_) in tors.items():
            if a:=v.get(r,0):
                add(v,d,-a)
                v[r]=a # store on its new basis vector; later vectors are zero here
        return v,{j:-a for j,a in w.items()}
    free=set(range(4*len(T)))-set(piv)
    def renorm(i):return tors[i][0] if i in tors else {i:1}
    for i in range(4*len(T)):
        a,w=normal(i)
        d=act(renorm,a);add(d,act(lambda s:cols[s],w))
        assert d=={i:1} and a.keys()<=(free|tors.keys())
        if i in free|tors.keys():assert act(lambda i:normal(i)[0],renorm(i))=={i:1}
    for s in D:
        a=act(lambda i:normal(i)[0],cols[s])
        assert all(i in tors and c%2==0 for i,c in a.items())
    print(name,'C4,C5,C6',len(atlas[1]),len(atlas[2]),len(D),
          'projected nonzero',len(nonzero),'unit',len(units),'two',len(tors),'free',len(free),
          'unit fill terms',sum(len(normal(i)[1]) for i in units),flush=True)
    # Export sparse certificates in rank-index space.  The low-level checker
    # below uses independent Lean boundary, face, and projection functions.
    B={m:(j,q) for d in (atlas[1],atlas[2]) for m,(j,q) in d.items()}
    def leanChain(v):
        return '['+', '.join(f'({i},{a})' for i,a in sorted(v.items()))+']'
    def binary(d,value):
        if not d:return '(0,0)'
        if len(d)==1:
            m,x=d[0];return value(x)
        h=len(d)//2
        return f'(if m < {d[h][0]} then '+binary(d[:h],value)+' else '+binary(d[h:],value)+')'
    ns='Exact'+name.title()
    with open(ns+'Data.lean','w') as f:
        def put(l):print(l,file=f)
        put('import LocalLinear\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\nnamespace '+ns)
        put(f'def masks : List Nat := {list(T)}')
        put(f'def pivots : List Nat := {sorted(free|tors.keys())}')
        put(f'def torsion : List Nat := {sorted(tors)}')
        for field,rows,value,typ,default in [
          ('identify',sorted(B.items()),str,'Nat × Nat','(0,0)'),
          ('compressedFast',sorted((s,cols[s]) for s in nonzero),leanChain,'TriangleLocal.Chain','[]')]:
            work=[rows[i:i+80] for i in range(0,len(rows),80)]
            # Exact-key leaves for sparse projected columns, but domain-tag
            # lookup only used at known geometric faces.
            def bmatch(d):
                if len(d)==1:
                    m,x=d[0];return f'(if m = {m} then {value(x)} else {default})'
                h=len(d)//2
                return f'(if m < {d[h][0]} then '+bmatch(d[:h])+' else '+bmatch(d[h:])+')'
            for i,chunk in enumerate(work):
                put(f'def {field}{i} (m : Nat) : {typ} := {bmatch(chunk)}')
            def grouped(lo,hi):
                if lo+1==hi:return f'{field}{lo} m'
                mid=(lo+hi)//2
                return f'(if m < {work[mid][0][0]} then {grouped(lo,mid)} else {grouped(mid,hi)})'
            put(f'def {field} (m : Nat) : {typ} := '+grouped(0,len(work)))
        for field,values in [
          ('normalRead',{i:normal(i)[0] for i in range(4*len(T))}),
          ('normalFill',{i:normal(i)[1] for i in range(4*len(T))}),
          ('normalReal',{i:renorm(i) for i in free|tors.keys()}),
          ('normalTwice',{i:w for i,(_,w) in tors.items()})]:
            put(f'def {field} : Nat → TriangleLocal.Chain')
            for i,v in sorted(values.items()):
                if v:put(f'  | {i} => '+leanChain(v))
            put('  | _ => []')
        put('end '+ns)
    with open(ns+'Sources.lean','w') as f:
        src='['+', '.join(f'(({D[m][0]},{D[m][1]}),{m})' for m in sorted(nonzero))+']'
        print(f'namespace {ns}\ndef sourceTags : List ((Nat × Nat) × Nat) := {src}\nend {ns}',file=f)
    return len(free),len(tors)

if __name__=='__main__':
    F=set(combinations(range(7),3))
    assert audit('full',F)==(50,2)
    G={tuple(sorted([i,(i+2*k)%7,(i+4*k)%7])) for k in (1,2,3) for i in range(7)}
    assert audit('triple',G)==(0,3)
