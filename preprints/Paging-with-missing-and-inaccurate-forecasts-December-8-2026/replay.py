"""Exhaustive coin transitions on finite masked/corrupted first-use phases.
All random trials are branched; phase and tape generation are reproducible.
"""
from itertools import combinations, product
from random import Random
from collections import Counter
from functools import lru_cache

INF=10**9
def check(k, order, at, hints, W, cap):
    returning=[(t,x) for x,t in zip(order,at) if x<k]
    c=k-len(returning)
    good=[t for t,x in returning if hints[x] is not None and abs(hints[x]-t)<=W]
    T = sum(t>=good[-c] for t,_ in returning) if len(good)>=c else len(returning)
    cutoff = good[-c]-2*W if len(good)>=c else INF
    stats=Counter()
    true=dict(zip(order,at))
    errors=sum(h is not None and (abs(h-true[x])>W if x in true else h!=INF) for x,h in enumerate(hints))
    @lru_cache(None)
    def visit(i, elig, holes, used):
        stats["states"]+=1
        if i==k:return
        x,t=order[i],at[i]
        elig=list(elig)
        holes=dict(holes)
        mode=0  # 0 greedy; 1 random, not capped; 2 random, capped
        err=0
        if x>=k:
            stats["clean"]+=1
        elif x in holes:
            mode,err,h=holes.pop(x)
            if mode==0:
                bad=abs(h-t)>W
                stats["bad" if bad else "in_tol"]+=1
                if bad:
                    used |= 1<<x
                    assert used.bit_count()<=errors
                    err+=1
                    if err==cap:
                        mode=2
                        stats["caps"]+=1
                else:
                    assert t>=cutoff or len(good)<c
                    mode=1
            if mode==1:
                assert sum(y<k for y in order[i+1:])+c<=c+T+2*W
                assert t>=cutoff or len(good)<c
            if mode:
                stats["random"]+=1
        else:
            elig.remove(x)
            visit(i+1,tuple(elig),tuple(sorted(holes.items())),used)
            return
        present=[y for y in elig if hints[y] is not None]
        if mode==0 and present:
            victims=[max(present,key=lambda y:(hints[y],y))]
        else:
            if mode==0:
                mode=1
                assert t>=cutoff or len(good)<c
            victims=elig
        if mode and x<k:
            m=sum(y<k for y in order[i+1:])+c
            shrinking=sum(y not in true or sum(z<k for z in order[order.index(y)+1:])+c<=m//2 for y in victims)
            assert m<4*c or 4*shrinking>=len(victims)
        for y in victims:
            h=hints[y] if mode==0 else 0
            visit(i+1,tuple(z for z in elig if z!=y),tuple(sorted((*holes.items(),(y,(mode,err,h))))),used)
    visit(0,tuple(range(k)),(),0)
    return stats

def run():
    rng=Random(8017); cases=0; stats=Counter()
    for k in range(2,7):
        for c in range(1,k):
            for clean in combinations(range(k),c):
                old=iter(range(k-c)); new=iter(range(k,k+c))
                order=[next(new) if i in clean else next(old) for i in range(k)]
                for W in (0,1,3):
                    at=[2*i+10 for i in range(k)]
                    where=dict(zip(order,at))
                    choices=[]
                    for x in range(k):
                        t=where.get(x,INF)
                        choices.append(sorted(set([None,t,t-W if t!=INF else 1,t+W if t!=INF else INF,1,INF]),key=lambda y:-1 if y is None else y))
                    samples=product(*choices) if k<=4 else (tuple(rng.choice(y) for y in choices) for _ in range(512))
                    for hints in samples:
                        stats.update(check(k,order,at,hints,W,1+(cases%3)))
                        cases+=1
    print(cases,dict(stats))
if __name__=='__main__':run()
