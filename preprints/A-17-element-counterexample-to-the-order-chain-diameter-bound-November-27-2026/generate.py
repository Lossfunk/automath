from collections import deque
from functools import cache
from pathlib import Path
drop={2,6,17,20}
def less(x,y):
    l,i=divmod(x,7);r,j=divmod(y,7)
    return (l==0 and r==1 and j-i in (0,1) or l==1 and r==2 and i-j in (0,1)
       or l==0 and r==2 and abs(i-j)<=1)
vs=[i for i in range(21) if i not in drop]
adj={i:sum(1<<j for j in vs if less(i,j) or less(j,i)) for i in vs}
def bits(x):
    while x:
        d=x&-x;x-=d;yield d.bit_length()-1
@cache
def encode(L):
    if not L:return [0]
    v,*tail=L
    rest=encode(tuple(tail))
    return rest+[x|(1<<v) for x in rest if x&adj[v]==0]
S=encode(tuple(vs)); N=len(S); full=(1<<N)-1
assert N==972
@cache
def conn(x):
    root=x&-x; seen=pending=root
    while pending:
        d=pending&-pending;pending-=d
        add=adj[d.bit_length()-1]&x&~seen;seen|=add;pending|=add
    return seen==x
edges=[[] for x in S]
for i,x in enumerate(S):
    for j in range(i):
        if conn(x^S[j]):
            edges[i].append(j);edges[j].append(i)
centers=[901120,59,524289,1024,9344,10752,98432,184,8219,122880,12299,24,384,4096,512,56,10240]
rows=[];ds=set()
for c in centers:
    j=S.index(c);q=deque([j]);d=[99]*N;p=[j]*N;d[j]=0
    while q:
        a=q.popleft()
        for b in edges[a]:
            if d[b]==99:
                d[b]=d[a]+1;p[b]=a;q.append(b);ds.add(S[a]^S[b])
    assert max(d)<=5
    rad=[sum(1<<i for i,x in enumerate(d) if x<=k) for k in range(6)]
    rows.append((j,d,p,rad))
for i in range(N):
    covered=0
    for _,d,_,r in rows:covered|=r[5-d[i]]
    assert covered==full
diff=sorted(ds)
assert len(diff)==528
whole=sum(1<<v for v in vs)
def tree(x):
    root=(x&-x).bit_length()-1; seen={root}; q=deque([root]);es=[]
    while q:
        a=q.popleft()
        for b in bits(adj[a]&x):
            if b not in seen:
                seen.add(b);q.append(b);es.append((vs.index(a),vs.index(b)))
    assert set(bits(x))==seen
    return vs.index(root),es
def arr(xs):return '#['+','.join(map(str,xs))+']'
# Split bit-packed data into 32 entries per chunk to bound kernel term sizes.
def pack(w,xs):
    return arr(hex(sum(v<<(w*i) for i,v in enumerate(xs[j:j+32]))) for j in range(0,len(xs),32))
p=Path(__file__).resolve().parent
with (p/'DataBand.lean').open('w') as f:
    print('namespace StanleyGraph\ndef limit : Nat := 972\ndef diffSize : Nat := 528\ndef pick (w : Array Nat) (bits i : Nat) : Nat := ((w[i/32]?.getD 0) / 2^(bits*(i%32))) % 2^bits',file=f)
    print(f'def am (i : Nat) : Nat := pick {pack(21,S)} 21 i',file=f)
    print(f'def dm (i : Nat) : Nat := pick {pack(21,diff)} 21 i',file=f)
    print('end StanleyGraph',file=f)
with (p/'DataTrees.lean').open('w') as f:
    print('namespace StanleyGraph\ndef trees : Array (Nat × List (Nat × Nat)) := #[',file=f)
    for x in diff+[whole]:
        root,es=tree(x); print(f'  ({root},[{",".join(f"({a},{b})" for a,b in es)}]),',file=f)
    print(']\nend StanleyGraph',file=f)
for k,(j,d,par,rad) in enumerate(rows):
    lookup={v:i for i,v in enumerate(diff)}
    de=[0 if i==j else lookup[S[i]^S[par[i]]] for i in range(N)]
    with (p/f'DataRow{k}.lean').open('w') as f:
        print(f'import BandPaths\nnamespace StanleyGraph\ndef row{k} : Row := ⟨{j},{pack(3,d)},{pack(10,par)},{pack(10,de)},{arr(map(hex,rad))}⟩\nend StanleyGraph',file=f)
print(f'independent sets: {N}; connected masks: {len(diff)}; size: {len(vs)}')
