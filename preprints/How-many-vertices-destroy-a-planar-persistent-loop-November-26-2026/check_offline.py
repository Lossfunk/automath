"""Check the separator scan against independent BFS on grids."""
from random import Random
from check import grid, radial, distances
from offline import all_nearest_later

def test():
    rng = Random(731)
    cases = 0
    for n in [4,5,7,10,15]:
        tris, edges = grid(n,n)
        ext = len(tris)
        G = radial(tris,edges)
        def xy(v):
            if v < ext:
                t = tris[v]
                return sum(w//n for w in t), sum(w%n for w in t)
            v -= ext+1
            return 3*(v//n), 3*(v%n)
        def sep(H):
            body = [v for v in H if v!=ext]
            if len(body)<=5:
                return list(H)
            coords = [xy(v) for v in body]
            ax = max(range(2), key=lambda k: max(p[k] for p in coords)-min(p[k] for p in coords))
            median = sorted(p[ax] for p in coords)[len(coords)//2]
            out = [v for v,p in zip(body,coords) if abs(p[ax]-median)<=2]
            if ext in H:
                out.append(ext)
            return out
        for _ in range(8):
            order = list(range(ext))
            rng.shuffle(order)
            expected = {q: distances(G,order[i+1:]+[ext])[0][q] for i,q in enumerate(order)}
            got = all_nearest_later(G,order,[ext],sep)
            assert expected == got
            cases += len(order)
    print(cases, "separator scores match independent BFS.")
if __name__ == "__main__":
    test()
