from itertools import combinations
from pathlib import Path
from statistics import median
from time import perf_counter
import argparse, hashlib, json, math, random, re, warnings
import networkx as nx
from mesh_count import blocks, count, gram_paths, gram_dist, tree

METHODS=['lap','series','paths','dist','hybrid']
def parse(fn):
    raw=Path(fn).read_text()
    def table(name):
        chunk=re.search(r'mpc\.'+name+r'\s*=\s*\[(.*?)\];',raw,flags=re.S)[1]
        return [l.split() for x in chunk.splitlines() if (l:=x.split('%',1)[0].strip().rstrip(';'))]
    return [int(r[0]) for r in table('bus')], [(int(r[0]),int(r[1])) for r in table('branch') if int(r[10])==1 and r[0]!=r[1]]
def roads():
    from scipy.io import loadmat
    a=loadmat('data/minnesota.mat',squeeze_me=True,struct_as_record=False)['Problem'].A.tocoo()
    g=nx.Graph()
    g.add_nodes_from(range(a.shape[0]))
    g.add_edges_from((int(i),int(j)) for i,j in zip(a.row,a.col) if i<j)
    h=g.subgraph(max(nx.connected_components(g),key=len))
    return list(h),list(h.edges)

def enum(n,es):
    total=0
    for subset in combinations(es,n-1):
        g=nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(subset)
        total+=nx.is_connected(g)
    return total
def check():
    trials=0
    for n in range(1,6):
        ed=list(combinations(range(n),2))
        for mask in range(1<<len(ed)):
            es=[x for j,x in enumerate(ed) if mask>>j&1]
            expected=enum(n,es)
            for method in METHODS+['star3']:
                assert count(range(n),es,method)==expected,(n,es,method)
            trials+=1
    rng=random.Random(2734)
    for _ in range(100):
        n=rng.randrange(2,7)
        es=[tuple(rng.sample(range(n),2)) for i in range(rng.randrange(15))]
        expected=enum(n,es)
        for method in METHODS+['star3']:
            assert count(range(n),es,method)==expected,(n,es,method)
        trials+=1
    print('enum checked',trials,flush=True)
def run(name,nodes,edges,reps,methods,approx):
    b=blocks(nodes,edges)
    assert b is not None,'matpower case disconnected'
    dims=sorted(((n-1,len(e)-n+1) for n,e in b),reverse=True)
    for n,e in b:
        if len(e)-n+1:
            args=tree(n,e)
            assert (gram_paths(*args)==gram_dist(*args)).all()
    print(name,len(nodes),len(edges),'blocks',len(b),'max dims',dims[:5],flush=True)
    ref=None
    timings={m:[] for m in methods}
    for k in range(reps):
        for method in methods[k%len(methods):]+methods[:k%len(methods)]:
            start=perf_counter(); result=count(nodes,edges,method); elapsed=perf_counter()-start
            if ref is None: ref=result
            assert result==ref,(name,method)
            timings[method].append(elapsed)
            print(name,method,elapsed,flush=True)
    print('RESULT',json.dumps(dict(case=name,n=len(nodes),m=len(edges),top_block_dims=dims[:5],times_s={a:median(b) for a,b in timings.items()},exact_digits=len(str(ref)),sha256=hashlib.sha256(str(ref).encode()).hexdigest())),flush=True)
    if approx:
        g=nx.MultiGraph()
        g.add_nodes_from(nodes); g.add_edges_from(edges)
        with warnings.catch_warnings(record=True) as w:
            f=nx.number_of_spanning_trees(g)
        print('NetworkX raw',f,'integer_equal',math.isfinite(f) and int(f)==int(ref),'warnings',[str(x.message) for x in w],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('cases',nargs='*')
    p.add_argument('--reps',type=int,default=3)
    p.add_argument('--methods',nargs='+',default=METHODS)
    p.add_argument('--check',action='store_true')
    p.add_argument('--approx',action='store_true')
    a=p.parse_args()
    if a.check: check()
    for name in a.cases:
        if name=='dense':
            g=nx.complete_graph(22)
            nodes,edges=list(g),list(g.edges)
        elif name=='minnesota': nodes,edges=roads()
        else: nodes,edges=parse('data/'+name+'.m')
        run(name,nodes,edges,a.reps,a.methods,a.approx)
