"""Public network status: paired seed rescaling, not distribution estimation."""
from collections import Counter
from math import gcd
from random import Random
from warnings import catch_warnings,simplefilter
import networkx as nx
from replay import graph
from sample import wilson,logdet,exact

def check(g):
    n=len(g); es=[(a,b,d['weight']) for a,b,d in g.edges(data=True)]
    assert set(g)==set(range(n))
    def key(t): return frozenset(frozenset(x) for x in t.edges())
    def stock(w,seed):
        return key(nx.random_spanning_tree(graph(n,[(a,b,w*c) for a,b,c in es]),
                                           weight='w',seed=seed))
    def normalized(es):
        d=gcd(*(w for _a,_b,w in es))
        return [(a,b,w//d) for a,b,w in es]
    for name,fun in [('stock',None),('exact',exact),('logdet',logdet),('wilson',wilson)]:
        stats=Counter()
        for seed in range(20):
            vals=[]
            for scale in (1,2**40):
                try:
                    if name=='stock': v=stock(scale,seed)
                    else:
                        data=[(a,b,c*scale) for a,b,c in es]
                        if name!='logdet': data=normalized(data)
                        v=fun(n,data,Random(seed))
                        assert nx.is_tree(nx.Graph((es[i][0],es[i][1]) for i in v))
                    vals.append(v)
                except Exception as e:
                    if name!='stock': raise
                    stats['error '+type(e).__name__]+=1
                    vals.append(None)
            stats['paired_valid']+=all(v is not None for v in vals)
            stats['different']+=all(v is not None for v in vals) and vals[0]!=vals[1]
        print(name,dict(stats),flush=True)
if __name__=='__main__':
    with catch_warnings():
        simplefilter('ignore',RuntimeWarning)
        check(nx.karate_club_graph())
