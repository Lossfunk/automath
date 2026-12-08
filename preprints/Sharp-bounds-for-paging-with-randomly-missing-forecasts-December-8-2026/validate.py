"""Exact rational replay of one complete phase and the lower-bound epochs."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, permutations

def real_phase(old,tape,mask):
    old=set(old); stop={a:(tape.index(a) if a in tape else len(tape)+a) for a in old}
    @lru_cache(None)
    def go(i,cache,marked):
        if i==len(tape): return Fraction(0)
        a=tape[i];C=set(cache);M=set(marked);marked=frozenset(M|{a})
        if a in C: return go(i+1,cache,marked)
        S=C-M
        if a not in old:
            allowed=S&mask
            S={max(allowed,key=stop.get) if allowed else min(S)}
        return 1+sum(go(i+1,frozenset((C-{q})|{a}),marked) for q in S)/len(S)
    return go(0,frozenset(old),frozenset()), stop

def compressed(k,script,ids,A):
    @lru_cache(None)
    def go(i,r,H):
        if i==len(script):return Fraction(0)
        s=script[i]; holes=set(H)
        if s=='C':
            S=set(range(r))-holes
            allowed=S&A
            q=min(allowed) if allowed else min(S,key=ids.__getitem__)
            return 1+go(i+1,r,frozenset(holes|{q}))
        r-=1
        if r not in holes: return go(i+1,r,H)
        holes.remove(r)
        S=set(range(r))-holes
        return 1+sum(go(i+1,r,frozenset(holes|{q})) for q in S)/len(S)
    return go(0,k,frozenset())

def test_upper():
    masks=0; phases=0
    for k in range(2,8):
        old=tuple(range(k))
        for c in range(1,k+1):
            clean=tuple(range(k,k+c))
            live=old[:k-c]
            for C in combinations(range(k),c):
                first=[];i=j=0
                for t in range(k):
                    if t in C: first.append(clean[i]);i+=1
                    else: first.append(live[j]);j+=1
                tape=tuple(x for t,x in enumerate(first) for x in ((x,) if t==0 else (x,first[t-1])))
                script=tuple('C' if x in clean else 'O' for x in first)
                phases+=1
                for mask in range(1<<k):
                    A={j for j in old if (mask>>j)&1}
                    cost,stop=real_phase(old,tape,A)
                    ids=sorted(old,key=stop.get,reverse=True)
                    hints={i for i,j in enumerate(ids) if j in A}
                    assert cost==compressed(k,script,ids,hints)
                    b=next((z for z in range(c,k+1) if len(hints&set(range(c,z)))>=c),k)
                    assert cost<=c*(5+4*((b//c).bit_length()-1))
                    assert cost<=c+b-c # elementary c + T check
                    masks+=1
    return phases,masks

def optimal_warm(k,trace,cache):
    cache=set(cache);count=0
    for i,q in enumerate(trace):
        if q in cache: continue
        count+=1
        if len(cache)==k:
            def nxt(x):
                try:return trace.index(x,i+1)
                except ValueError:return len(trace)
            cache.remove(max(cache,key=nxt))
        cache.add(q)
    return count

def test_lower():
    reps=0
    for L in range(2,7):
        core=list(range(L+1));D=list(range(L+1,L+3))
        for perm in permutations(core):
            reveal=list(perm[:-1]);prefix=[];challenge=[]
            for q in reveal:
                challenge+=D+prefix+[q]
                prefix=[q]+prefix
            challenge+=D+prefix
            tr=core+challenge
            assert sum(x in core for x in tr)==L+1+L+L*(L+1)//2
            for prev in core:
                start=set(D)|{x for x in core if x!=prev}
                assert optimal_warm(L+len(D),tr,start)<=3
                reps+=1
    return reps

if __name__=='__main__':
    print('Upper: phase tapes and exact mask-conditioned event/compressed comparisons:',test_upper())
    print('Lower: exact warm-start Belady checks on reset/sweep witnesses:',test_lower())
