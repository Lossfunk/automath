"""Exact offline nearest-later scoring with a supplied separator oracle.

G is a symmetric adjacency dict; order is earliest to latest, and permanent
contains all permanently unfilled face nodes. Both sets should contain faces
only, never vertices of the original triangulation. A linear-time balanced
planar separator routine gives O(N**1.5) work and O(N) live storage.
"""
from collections import deque

def _dist(G, source):
    d = {source: 0}
    q = deque([source])
    while q:
        u = q.popleft()
        for v in G[u]:
            if v not in d:
                d[v] = d[u]+1
                q.append(v)
    return d

def all_nearest_later(G, order, permanent, separator):
    permanent = set(permanent)
    order = list(order)
    ans = {q: None for q in order}
    def visit(H, queries, stable):
        if not queries:
            return
        S = set(separator(H))
        if not S or not S.issubset(H):
            raise ValueError("The separator must be a nonempty subset of its region.")
        for s in S:
            d = _dist(H, s)
            best = min((d[t] for t in stable if t in d), default=None)
            for q in reversed(queries):
                if q not in d:
                    continue
                if best is not None:
                    score = d[q]+best
                    if ans[q] is None or score < ans[q]:
                        ans[q] = score
                best = d[q] if best is None else min(best,d[q])
        # Find the components of H-S without repeated graph copies.
        idx, bins = {}, []
        for start in H:
            if start in S or start in idx:
                continue
            b = len(bins)
            vs = [start]
            idx[start] = b
            for u in vs:
                for v in H[u]:
                    if v not in S and v not in idx:
                        idx[v] = b
                        vs.append(v)
            bins.append(vs)
        qr = [[] for _ in bins]
        ps = [set() for _ in bins]
        for q in queries:
            if q in idx:
                qr[idx[q]].append(q)
        for v in stable:
            if v in idx:
                ps[idx[v]].add(v)
        for b, vs in enumerate(bins):
            if qr[b]:
                visit({u: [v for v in H[u] if idx.get(v) == b] for u in vs}, qr[b], ps[b])
    visit(G, order, permanent)
    return ans
