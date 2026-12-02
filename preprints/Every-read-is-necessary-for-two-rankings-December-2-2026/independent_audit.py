from itertools import permutations, product
from fractions import Fraction
from functools import cache
from math import inf


def audit(m, objective):
    """Independently compare each transcript with ALL completions."""
    names = tuple(range(m))
    permutations_ = list(permutations(names))
    universe = list(product(permutations_, repeat=2))
    depths = tuple(product(range(m), repeat=2))
    truth = {}
    transcripts = {}
    for l, r in universe:
        ranks_l = tuple(l.index(c) for c in names)
        ranks_r = tuple(r.index(c) for c in names)
        vals = tuple(objective(ranks_l[c], ranks_r[c]) for c in names)
        w = frozenset(c for c in names if vals[c] == min(vals))
        truth[l, r] = w
        for i, j in depths:
            T = l[:i], r[:j]
            prev = transcripts.setdefault(T, w)
            if prev != w:
                transcripts[T] = None
    oracle = {}
    for l, r in universe:
        good = [(i, j) for i, j in depths if transcripts[l[:i], r[:j]] is not None]
        oracle[l, r] = min(i+j for i, j in good)
        i, j = 0, 0
        while True:
            a = {c:k for k,c in enumerate(l[:i])}
            b = {c:k for k,c in enumerate(r[:j])}
            if i == m-1: a.update({c:i for c in names if c not in a})
            if j == m-1: b.update({c:j for c in names if c not in b})
            bounds = [objective(a.get(c,i), b.get(c,j)) for c in names]
            val = min(bounds)
            C = [c for c in names if bounds[c]==val and (c not in a or c not in b)]
            if not C:
                result = frozenset(c for c in names if bounds[c]==val)
                assert result == truth[l,r]
                assert transcripts[l[:i],r[:j]] == result
                break
            c = C[0]
            if c not in a and (c in b or i <= j):
                i += 1
            else:
                j += 1
            if objective(m-1,0) == objective(0,m-1):
                assert all(i <= u and j <= v for u,v in good)
        if objective(m-1,0) == objective(0,m-1):
            assert i+j == oracle[l,r]
    return universe, truth, oracle


def weighted_minimax():
    m = 3
    perms = list(permutations(range(m)))
    ids = tuple(product(perms, repeat=2))
    wins = {}
    for a,b in ids:
        cost = [2*a.index(c)+b.index(c) for c in range(m)]
        wins[a,b] = frozenset(c for c in range(m) if cost[c] == min(cost))
    cert_cost = {
      (a,b): min(i+j for i,j in product(range(3),repeat=2)
             if all(wins[c,d] == wins[a,b] for c,d in ids if c[:i]==a[:i] and d[:j]==b[:j]))
      for a,b in ids
    }
    @cache
    def game(x,y):
        ps = [p for p in ids if p[0][:len(x)]==x and p[1][:len(y)]==y]
        if len({wins[p] for p in ps})==1:
            return Fraction(len(x)+len(y),min(cert_cost[p] for p in ps))
        left = max((game(x+(c,),y) for c in range(3) if c not in x),default=inf) if len(x)<2 else inf
        right = max((game(x,y+(c,)) for c in range(3) if c not in y),default=inf) if len(y)<2 else inf
        return min(left,right)
    assert game((),()) == Fraction(4,3)
    return game((),())


if __name__ == '__main__':
    count = 0
    for m in range(2, 6):
        L = [r*r for r in range(m)]
        R = [r if r != m-1 else (m-1)**2 for r in range(m)]
        for J in [lambda l,r:l+r, lambda l,r:l+r+min(l,r), lambda l,r:L[l]+R[r]+l*r]:
            count += len(audit(m,J)[0])
    print('Balanced exhaustive two-permutation profiles (three scores):',count)
    print('Unbalanced weighted minimax over all 36 profiles:',weighted_minimax())
