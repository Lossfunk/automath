"""Independent finite cross-check of the reduction, using only endpoints."""
from collections import defaultdict
from itertools import product
from random import Random


def instance(variables, clauses):
    ports = { (v, 4*c+j): c for c, row in enumerate(clauses)
              for j, v in enumerate(row) }
    n = 4*len(clauses)+1
    out = []
    for v in range(variables):
        for i in range(n):
            left, right = ('L',v,i), ('R',v,i)
            dest = ('C',ports[v,i]) if (v,i) in ports else ('SignalLeaf',v,i)
            nxt = ('L',v,i+1) if i+1 < n else ('EndLeaf',v)
            out += [(left,right,2), (dest,right,4), (nxt,right,4),
                    (left,('PadLeaf',v,i),4)]
        out.append((('L',v,0),('StartLeaf',v),4))
    return out


def lock_edges(edges):
    out = []
    for i,(l,r,p) in enumerate(edges):
        if p != 2:
            out.append((l,r,p))
        else:
            right = ('LockRight',i)
            left = ('LockLeft',i)
            out += [(l,right,p), (left,right,p), (left,r,p)]
    return out


def has_calendar(edges):
    domains = [(5,10) if p == 2 else (1,2,4,8) for l,r,p in edges]
    if domains:
        domains[0] = (5,)  # Global one-day rotation swaps the short edge's parity.
    incidence = defaultdict(list)
    for i,(l,r,p) in enumerate(edges):
        incidence[l].append(i)
        incidence[r].append(i)
    assert max((sum(4//edges[i][2] for i in v) for v in incidence.values()),
               default=0) <= 4
    assert len({(l,r) for l,r,p in edges}) == len(edges)
    nbr = [set(incidence[l]+incidence[r])-{i} for i,(l,r,p) in enumerate(edges)]

    def solve(dom):
        todo = [i for i,d in enumerate(dom) if len(d)==1]
        while todo:
            i = todo.pop()
            for j in nbr[i]:
                d = tuple(x for x in dom[j] if not x & dom[i][0])
                if not d:
                    return False
                if len(d) < len(dom[j]):
                    dom[j] = d
                    if len(d)==1:
                        todo.append(j)
        branch = [i for i,d in enumerate(dom) if len(d)>1]
        if not branch:
            return True
        i = min(branch,key=lambda i:(len(dom[i]),edges[i][2],-len(nbr[i])))
        for x in dom[i]:
            temp=dom[:]
            temp[i]=(x,)
            if solve(temp):
                return True
        return False

    return solve(domains)


def main():
    rng = Random(20261130)
    rows = list(product(range(3),repeat=4))
    cases = [(3,[r]) for r in rows]
    cases += [(v, [tuple(rng.randrange(v) for _ in range(4)) for _ in range(m)])
              for v in (2,3,4) for m in (2,3,4,5) for _ in range(10)]
    n_yes = 0
    for v, clauses in cases:
        sat = any(all(sum(x[j] for j in row)==2 for row in clauses)
                  for x in product((0,1),repeat=v))
        assert sat == has_calendar(instance(v,clauses)), (v,clauses)
        assert sat == has_calendar(lock_edges(instance(v,clauses))), (v,clauses)
        n_yes += sat
    print(f"{len(cases)} instances checked independently, before and after phase locks: {n_yes} YES, {len(cases)-n_yes} NO.")


if __name__ == "__main__":
    main()
