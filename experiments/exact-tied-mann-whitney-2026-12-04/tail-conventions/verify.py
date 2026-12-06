"""Compare exact two-sided definitions on fixed UCI wine-rating samples."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from exact import counts

CASES = [
    ([5,5,5,6,4], [6,6,7,7,6,5], (34, 21, 462)),
    ([5,5,7,4,5,5,5,4], [5,5,6,5,6,6,6,5,6,6,7,5], (5022, 6568, 125970)),
    ([5,5,5,6,4], [6,6,7,7,6], None),
]

def audit(x, y):
    z, k = x + y, len(x)
    ranks = [2 * sum(b < a for b in z) + sum(b == a for b in z) + 1 for a in z]
    w, m = sum(ranks[:k]), k * (len(z) + 1)
    h = Counter(map(sum, combinations(ranks, k)))
    n = sum(h.values())
    lo = sum(c for s,c in h.items() if s <= w)
    hi = sum(c for s,c in h.items() if s >= w)
    absolute = sum(c for s,c in h.items() if abs(s-m) >= abs(w-m))
    doubled = min(n, 2*min(lo, hi))
    groups = list(Counter(ranks).items())
    d = abs(w-m)
    assert counts(groups, k, w)[:3] == (lo, hi, n)
    assert absolute == (counts(groups, k, m-d)[0] + counts(groups, k, m+d)[1] if d else n)
    return doubled, absolute, n

if __name__ == '__main__':
    from scipy import __version__, stats
    print('SciPy', __version__)
    for x,y,want in CASES:
        doubled,absolute,n = audit(x,y)
        if want is not None:
            assert (doubled,absolute,n) == want
        else:
            assert doubled == absolute
        native = stats.mannwhitneyu(x,y,method=stats.PermutationMethod(n_resamples=float('inf'), batch=512)).pvalue
        assert abs(native-doubled/n) < 1e-12
        print(f'{len(x)}:{len(y)}  doubled {doubled}/{n}  centered {absolute}/{n}  SciPy {native:.15g}')
