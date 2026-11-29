"""Independent finite check of the structural test and rotation certificates."""
from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product

def is_matching(edges, use):
    endpoints = [v for i in use for v in edges[i]]
    return len(endpoints) == len(set(endpoints))

def next_states_feasible(edges, periods):
    n = len(edges)
    matchings = [set(q) for mask in range(1 << n)
                 if is_matching(edges, q := [j for j in range(n) if (mask >> j) & 1])]
    seen = set()
    active = set()
    def explore(s):
        if s in active:
            return True
        if s in seen:
            return False
        seen.add(s); active.add(s)
        for m in matchings:
            t = tuple(0 if j in m else s[j]+1 for j in range(n))
            if all(a < p for a, p in zip(t, periods)) and explore(t):
                return True
        active.remove(s)
        return False
    return explore((0,) * n)

def structural(edges, periods):
    incident = defaultdict(list)
    for i, uv in enumerate(edges):
        for v in uv:
            incident[v].append(i)
    if any(sum((F(1, periods[i]) for i in inc), F(0)) >= 1
           for inc in incident.values()):
        return None
    parent = list(range(len(edges)))
    def rep(a):
        while parent[a] != a:
            a = parent[a]
        return a
    neq = []
    for inc in incident.values():
        if len(inc) == 2:
            a, b = inc
            if periods[a] != periods[b]:
                parent[rep(a)] = rep(b)
            else:
                neq.append((a,b))
    q = defaultdict(set)
    for a, b in neq:
        x, y = rep(a), rep(b)
        if x == y:
            return False
        q[x].add(y); q[y].add(x)
    color = {}
    for x in {rep(a) for a in range(len(edges))}:
        assert len(q[x]) <= 2
        color[x] = min(set(range(3)) - {color[y] for y in q[x] if y in color})
    calendar = [{i for i,p in enumerate(periods) if (color[rep(i)] == t) == (p == 3)}
                for t in range(3)]
    assert all(is_matching(edges, m) for m in calendar)
    for i,p in enumerate(periods):
        for t in range(3):
            assert any(i in calendar[(t+j)%3] for j in range(p))
    return True

total = no = 0
for n in range(1,6):
    pairs = list(combinations(range(n),2))
    for graph in product((0,2,3),repeat=len(pairs)):
        edges = [e for e,p in zip(pairs,graph) if p]
        periods = tuple(p for p in graph if p)
        pred = structural(edges,periods)
        if pred is None:
            continue
        total += 1
        assert pred == next_states_feasible(edges,periods), (edges,periods,pred)
        no += not pred
print(f'All {total} simple weighted graphs on at most five labeled vertices with load <1:'
      f' {no} infeasible, structural test agrees with independent finite-state oracle.')

for s in range(1,101):
    n = 2*s+1
    edges = [(i,(i+1)%n) for i in range(n)]
    orbit = [{(a+i)%n for i in range(1,n,2)} for a in range(n)]
    assert all(is_matching(edges, use) for use in orbit)
    weights = [F(1,3*s) + (F(1,6) if a==0 else 0) for a in range(n)]
    assert sum(weights) == F(5,6)+F(1,3*s)
    for e in range(n):
        assert sum(w for w,use in zip(weights,orbit) if e in use) == F(1, 2 if e%2 else 3)
print('Exact rotation certificate verified for cycle lengths 3 through 201.')
