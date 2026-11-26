"""Exact whole-power rank via the sparse window of potentially deficient blocks."""
from rank_residue import noferini_block_rank, exact_rank


def noferini_power_rank(m, n, d, ell):
    if min(m, n, d) <= 0 or ell < 0:
        raise ValueError("Require m,n,d > 0 and ell >= 0")
    if m > n:
        m, n = n, m
    if ell == 0:
        return m * n
    b = ell * d
    M = m + n - b
    if M <= 1:
        return 0
    h = min(m, M // 2)
    total = h * (M - h)
    lo, hi = max(n, b) + 1, m + min(n, b)
    for k in range(lo, hi):
        capacity = min(m, k - b, m + n - k)
        total -= capacity - noferini_block_rank(m, n, d, ell, k)
    return total


if __name__ == "__main__":
    for m,n,d,ell in [(10**9,10**9,1000,3),(10**6,10**9,1000,3)]:
        rank=noferini_power_rank(m,n,d,ell)
        b=d*ell
        print("rank:", rank, "nullity:",m*n-rank,
              "candidate blocks:",max(0,m-abs(n-b)-1),
              "old block count:",max(0,m+n-b-1))

def _truncated_symbol_power(d, ell, m):
    def mul(a, b):
        out = [0] * min(m, len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j in range(min(len(b), m-i)):
                out[i+j] += x*b[j]
        return out

    a = [1] * min(m, d+1)
    out = [1]
    while ell:
        if ell & 1:
            out = mul(out, a)
        ell >>= 1
        if ell:
            a = mul(a, a)
    return out


def noferini_power_rank_small_side(m, n, d, ell):
    """Rank using at most m-1 blocks and coefficients below degree m."""
    if min(m, n, d) <= 0 or ell < 0:
        raise ValueError("Require m,n,d > 0 and ell >= 0")
    if m > n:
        m, n = n, m
    if ell == 0:
        return m*n
    b = ell*d
    M = m+n-b
    if M <= 1:
        return 0
    h = min(m, M//2)
    rank = h*(M-h)
    lo = max(n,b)+1
    hi = m+min(n,b)
    if lo >= hi:
        return rank
    coef = _truncated_symbol_power(d, ell, m)
    for k in range(lo, hi):
        c = k-n
        C = m-c
        R = min(m, k-b, m+n-(k-b))
        block = [[coef[j-i+c] if 0 <= j-i+c < len(coef) else 0
                  for j in range(C)] for i in range(R)]
        rank -= min(R,C) - exact_rank(block,C)
    return rank


def noferini_jordan_counts_small_side(m, n, d):
    """Sorted list (size, multiplicity) for nilpotent H_d(N_m,N_n)."""
    from functools import lru_cache
    if min(m, n, d) <= 0:
        raise ValueError("Require m,n,d > 0")
    if m > n:
        m, n = n, m

    @lru_cache(None)
    def rank(ell):
        return noferini_power_rank_small_side(m,n,d,ell)

    lo = max(1, (n-m+1)//d)
    hi = (m+n-2)//d+1
    out = []
    for ell in range(lo, hi+1):
        mult = rank(ell-1)-2*rank(ell)+rank(ell+1)
        if mult:
            out.append((ell,mult))
    return out
