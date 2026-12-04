import argparse
from collections import Counter
from fractions import Fraction
import inspect, math, random, sys, warnings
import networkx as nx
from sample import exact, logdet, wilson, oracle

def graph(n,es):
    g=nx.Graph()
    g.add_nodes_from(range(n))
    for a,b,w in es: g.add_edge(a,b,w=float(w))
    return g

class Script(random.Random):
    def shuffle(self,x):
        x.sort(key=lambda e:tuple(sorted(e)))
    def uniform(self,a,b):
        return 0.9

def trace(g):
    code=inspect.unwrap(nx.random_spanning_tree).__code__
    target=[line for line,s in enumerate(inspect.getsourcelines(inspect.unwrap(nx.random_spanning_tree))[0],code.co_firstlineno) if 'if z > threshold:' in s][0]
    rows=[]
    def watch(frame,event,arg):
        if event=='call': return watch if frame.f_code is code else None
        if event=='line' and frame.f_lineno==target:
            loc=frame.f_locals
            w=[loc[v] for v in ('u','v','G_total_tree_weight','G_e_total_tree_weight','threshold','z')]
            rows.append(w)
        return watch
    sys.settrace(watch)
    try: return list(nx.random_spanning_tree(g,weight='w',seed=Script()).edges()), rows
    finally: sys.settrace(None)

def report(n,base,trials,name,scale):
    g=graph(n,[(a,b,w*scale) for a,b,w in base])
    ix={frozenset((a,b)):i for i,(a,b,w) in enumerate(base)}
    ref=oracle(n,base)
    den=sum(ref.values())
    print(name,'probabilities',{tuple(sorted(k)):str(Fraction(v,den)) for k,v in ref.items()},flush=True)
    for method in ('stock','exact','logdet','wilson'):
        rng=random.Random(6102)
        r=Counter()
        errors=Counter()
        es=[(a,b,w*scale) for a,b,w in base]
        for _ in range(trials):
            try:
                if method=='stock':
                    t=nx.random_spanning_tree(g,weight='w',seed=rng)
                    key=frozenset(ix[frozenset(x)] for x in t.edges())
                else: key=globals()[method](n,es,rng)
                r[key]+=1
            except Exception as e:
                if method != 'stock': raise
                errors[type(e).__name__]+=1
        # Include failures as a separate unsupported outcome in total variation.
        tv=(sum(abs(r[k]/trials-ref.get(k,0)/den) for k in ref.keys()|r.keys())+sum(errors.values())/trials)/2
        print(name,method,'total',trials,'TV',round(tv,6),'counts',{tuple(sorted(k)):v for k,v in sorted(r.items(),key=lambda kv:tuple(sorted(kv[0])))},'errors',dict(errors),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--trials',type=int,default=2500)
    a=p.parse_args()
    print('NetworkX',nx.__version__,flush=True)
    triangle=[(0,1,1),(0,2,1),(1,2,2)]
    square=[(0,1,1),(0,2,3),(0,3,2),(1,2,2),(1,3,1),(2,3,3)]
    with warnings.catch_warnings():
        warnings.simplefilter('ignore',RuntimeWarning)
        for s in (1,2**600):
            g=graph(3,[(u,v,s*w) for u,v,w in triangle])
            selected,rows=trace(g)
            print('trace',s.bit_length()-1,selected,rows,flush=True)
            assert ((0,1) in selected or (1,0) in selected)==(s==2**600)
            if s==1: assert abs(rows[0][4]-0.6)<1e-12
            else: assert math.isnan(rows[0][4])
        for name,n,base in [('triangle',3,triangle),('triangle_stress',3,[(0,1,1),(0,2,8),(1,2,8)]),('K4',4,square)]:
            for bits in (0,600):
                report(n,base,a.trials,name+' '+str(bits),2**bits)
        for w in (1.,0.01):
            cycle=nx.cycle_graph(192)
            nx.set_edge_attributes(cycle,w,'w')
            try:
                tree=nx.random_spanning_tree(cycle,weight='w',seed=9)
                print('cycle',w,len(tree.edges()),flush=True)
            except Exception as e: print('cycle',w,type(e).__name__,str(e),flush=True)
