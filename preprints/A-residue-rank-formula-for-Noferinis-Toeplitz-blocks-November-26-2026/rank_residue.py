"""Exact rank of a rectangular Toeplitz block with symbol (1+z+...+z^d)^ell."""
from fractions import Fraction


def exact_rank(rows, columns):
    a = [[Fraction(v) for v in row] for row in rows]
    i = 0
    for j in range(columns):
        pivot = next((p for p in range(i, len(a)) if a[p][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        for p in range(i + 1, len(a)):
            if a[p][j]:
                ratio = a[p][j] / a[i][j]
                for k in range(j, columns):
                    a[p][k] -= ratio * a[i][k]
        i += 1
        if i == len(a):
            break
    return i


def toeplitz_rank(R, C, c, d, ell):
    if min(R, C, c, d, ell) < 0 or c > ell * d or R > c + C:
        raise ValueError("Require R,C,d,ell ≥ 0, 0 ≤ c ≤ ell*d and R ≤ c+C")
    D = d + 1
    s, e, U = c + C - R, c + C, ell * d + C
    bounds = sorted({0, D, s % D, e % D, U % D})
    local_nullity = 0
    deficient = []
    force_full_rank = False

    def first_q(bound, r):
        return max(0, (bound - r + D - 1) // D)

    for lo, hi in zip(bounds, bounds[1:]):
        q1, q2, q3 = (first_q(b, lo) for b in (s, e, U))
        a = q1 + q3 - q2
        length = hi - lo
        local_nullity += length * max(0, a - ell)
        if a < ell:
            if length >= a + 1:
                force_full_rank = True
            else:
                deficient.append((lo, hi, q1, q2, q3, a))

    if force_full_rank:
        joint_rank = ell
    else:
        rows = []
        for lo, hi, q1, q2, q3, a in deficient:
            for r in range(lo, hi):
                p = [1]
                for q in (*range(q1), *range(q2, q3)):
                    t = D * q + r
                    nxt = [0] * (len(p) + 1)
                    for j, pj in enumerate(p):
                        nxt[j] -= t * pj
                        nxt[j + 1] += pj
                    p = nxt
                for j in range(ell - a):
                    rows.append([0] * j + p + [0] * (ell - j - len(p)))
        joint_rank = exact_rank(rows, ell)
    return C - (local_nullity + ell - joint_rank)


def noferini_block_rank(m, n, d, ell, k):
    if not (0 < m <= n and 0 < d and 0 < ell and ell * d < k < m + n):
        raise ValueError("Outside Definition 4.10")
    u = lambda i: min(m, i, m + n - i)
    return toeplitz_rank(u(k - ell * d), u(k), min(ell * d, max(0, k - n)), d, ell)


if __name__ == "__main__":
    print(noferini_block_rank(4, 8, 3, 2, 9))
    print(noferini_block_rank(6, 6, 2, 1, 7))
    print(noferini_block_rank(6, 11, 3, 3, 13))
    print(noferini_block_rank(10**9, 10**9, 1000, 3, 1000001500))
