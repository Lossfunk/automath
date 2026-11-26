"""Exact finite sanity checks for the planar-incidence reduction (standard library)."""
from collections import defaultdict, deque
from itertools import combinations
from random import Random

def grid(rows, cols):
    triangles = []
    for i in range(rows-1):
        for j in range(cols-1):
            a, b, c, d = (i*cols+j, i*cols+j+1, (i+1)*cols+j, (i+1)*cols+j+1)
            triangles += [(a, b, d), (a, c, d)]
    exterior = len(triangles)
    incidence = defaultdict(list)
    for f, vertices in enumerate(triangles):
        for e in combinations(sorted(vertices), 2):
            incidence[e].append(f)
    for e, fs in incidence.items():
        if len(fs) == 1:
            fs.append(exterior)
    return triangles, incidence

def graph(vertices, edges):
    adj = {u: [] for u in vertices}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj

def radial(triangles, incidence):
    F = len(triangles) + 1
    exterior = F - 1
    arcs = [(f, F+v) for f, t in enumerate(triangles) for v in t]
    arcs += [(exterior, F+v) for e, fs in incidence.items() if exterior in fs for v in e]
    return graph(range(F + 1 + max(v for t in triangles for v in t)), arcs)

def distances(adjacency, seeds):
    d = {v: 0 for v in seeds}
    owner = {v: v for v in seeds}
    q = deque(seeds)
    while q:
        u = q.popleft()
        for v in adjacency[u]:
            if v not in d:
                d[v], owner[v] = d[u] + 1, owner[u]
                q.append(v)
    return d, owner

def owner_conflict(adjacency, labels):
    d, own = distances(adjacency, list(labels))
    return min((d[u]+1+d[v] for u in d for v in adjacency[u]
                if labels[own[u]] != labels[own[v]]), default=None)

def exact_dual_cut(faces, incidence, present_edges, vertices, labels):
    """Independent ground truth: enumerate vertex sets, then raw dual components."""
    for k in range(len(vertices)+1):
        for D in combinations(sorted(vertices), k):
            s = set(D)
            adj = graph(faces, [tuple(fs) for e, fs in incidence.items()
                                if e not in present_edges or not s.isdisjoint(e)])
            seen = set()
            for a, color in labels.items():
                if a in seen:
                    continue
                d, _ = distances(adj, [a])
                if any(b in d and c != color for b, c in labels.items()):
                    return k
                seen.update(d)
    return None

def quotient_radial(faces, incidence, present_edges, present_vertices, triangles):
    """Contract free dual components; build paid radial incidences."""
    free = graph(faces, [tuple(fs) for e, fs in incidence.items() if e not in present_edges])
    reps = {}
    for f in faces:
        if f not in reps:
            d, _ = distances(free, [f])
            for g in d:
                reps[g] = f
    F = len(triangles) + 1
    ext = F-1
    arcs = [(reps[f], F+v) for f, t in enumerate(triangles) for v in t if v in present_vertices]
    arcs += [(reps[ext], F+v) for e, fs in incidence.items() if ext in fs
             for v in e if v in present_vertices]
    return graph(set(reps.values()) | {F+v for v in present_vertices}, arcs), reps

def test():
    rng = Random(701)
    death_tests = labelled_tests = 0
    for rows, cols, reps in [(2,3,45), (3,3,45), (3,4,45), (4,4,12)]:
        tris, edge_faces = grid(rows, cols)
        ext = len(tris)
        faces = range(ext+1)
        static = radial(tris, edge_faces)
        simplices = [(v,) for v in range(rows*cols)] + list(edge_faces) + tris
        for _ in range(reps):
            order = {}
            left = set(simplices)
            while left:
                candidates = sorted(s for s in left if len(s) == 1 or
                                    all(t in order for t in combinations(s, len(s)-1)))
                t = rng.choice(candidates)
                order[t] = len(order)
                left.remove(t)
            for tau, death in enumerate(tris):
                timestep = order[death]
                future = [f for f, t in enumerate(tris) if order[t] > timestep]+[ext]
                edges = {e for e in edge_faces if order[e] < timestep}
                verts = {v for v in range(rows*cols) if order[(v,)] < timestep}
                delta = distances(static, future)[0][tau]
                assert delta % 2 == 0
                labels = {f: 0 for f in future}
                labels[tau] = 1
                actual = exact_dual_cut(faces, edge_faces, edges, verts, labels)
                assert delta//2 == actual, (rows, cols, tau, delta, actual)
                death_tests += 1
                # Test arbitrary compatible terminal labels, not just a single 1.
                contract, cls = quotient_radial(faces, edge_faces, edges, verts, tris)
                finite_labels = {cls[f]: rng.randrange(4) for f in future+[tau]}
                finite_labels[cls[ext]] = 0
                labels = {f: finite_labels[cls[f]] for f in future+[tau]}
                prediction = owner_conflict(contract, finite_labels)
                assert prediction is None or prediction % 2 == 0
                actual = exact_dual_cut(faces, edge_faces, edges, verts, labels)
                assert (None if prediction is None else prediction//2) == actual
                labelled_tests += 1
    print(f"{death_tests} death events and {labelled_tests} arbitrary-label cases matched exhaustive deletion.")
if __name__ == "__main__":
    test()
