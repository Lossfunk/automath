# Exact SymPy discriminants over polynomial coefficient rings

## Applications of the result

[SymPy #30517](https://github.com/sympy/sympy/issues/30517) tracks slow discriminants when the coefficients themselves are polynomials. [PR #31565](https://github.com/sympy/sympy/pull/31565) already fixed degree 1–4 on current development source. This replay tests higher degree, where the exact fallback generates and cancels large intermediate polynomial expressions.

A **small local bridge to existing FLINT multivariate arithmetic** gave the most practical improvement. It packs the outer variable and coefficient variables into FLINT's multivariate polynomial type, uses the existing exact discriminant, and returns the same SymPy expression. This changes the computation, not the mathematical discriminant.

| Same public API output | Unpatched SymPy | Local direct FLINT bridge |
| --- | ---: | ---: |
| 1,634 degree-five polynomials from real Source Serif 4 Bézier outlines | 9.48 s | 3.27 s |
| Dense synthetic degree-five #30517-style instance | 968 ms | 25.1 ms |

Medians of three interleaved runs, cache cleared each run; input Poly construction/font extraction excluded; coefficients converted back to the real public SymPy expression inside the timer. Outputs of all 1,634 font curves matched exactly. In the font experiment the polynomial describes stationary squared distance from a moving query point to a cubic curve. Its discriminant is a candidate locus for repeated stationary roots; this is **not** point-to-curve distance, glyph-rendering speed, or evidence a renderer uses this precomputation. The underlying [degree-five nearest-point equation is established](https://github.com/erich666/GraphicsGems/blob/master/gems/NearestPoint.c).

### Tested alternative: exact signed-integer packing

Use one integer specialization whose digit locations encode the parameter monomials. This replaces a multivariate discriminant with an integer-polynomial discriminant; the result can be decoded without guessing only if the certificate bounds lane collisions and carries. With the same coefficient-dictionary output on one dense sextic, direct FLINT took **72.8 ms**, packing **15.4 ms**, and grid evaluation with exact Newton interpolation **19.3 ms**. Converting all outputs to SymPy expressions narrows this benefit: totals for eight sextics were **1.329 s**, **0.763 s**, and **0.759 s** respectively. For the dense degree-eight case interpolation won (48.1 ms vs packing's 323 ms, raw dictionaries). For the font data direct FLINT also won (203 ms vs 287 ms, raw dictionaries). A three-parameter quintic exceeded the 245,000-byte packing guard and was rejected before evaluation. Packed arithmetic matched direct FLINT on 630 signed, sparse cases as well as all real font curves.

### Why the packing is exact

For a degree-(n) polynomial (f) with leading coefficient (a), the symmetric Bézout matrix (B) comes from ((f(x)f'(y)-f(y)f'(x))/(x-y)). At the distinct roots, the diagonal entries of this form in evaluation coordinates are (f'(alpha)^2) and the off-diagonal entries vanish. The Vandermonde determinant squared then gives (det B=a^2operatorname{disc} f); polynomial identity extends the calculation to repeated roots. In (B) the last row and column are divisible by (a), with two factors at the corner. Removing these factors therefore gives a division-free polynomial matrix for the discriminant. This follows standard [Bézoutian determinant arguments](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Sturmfels/cbms.pdf); an upstream comment already suggested the normalized matrix, and Kronecker substitution and interpolation are established.

The product of row sums of entry coefficient norms bounds the determinant's coefficient norm. Per-axis degree bounds come from sums of the largest entry degrees by row, capped by the uniform degree bound from total coefficient homogeneity (2n-2). Use mixed-radix strides wider than both the result and input support along each axis. The digit base is more than twice the coefficient bound, so signed digits are uniquely recoverable; the leading coefficient also cannot specialize to zero. Lean 4.19.0 with pinned Mathlib verifies signed-digit uniqueness, no first-axis radix alias, factor bookkeeping, and coefficient triangle/product inequalities. The full Bézoutian identity, Python and FLINT are not mechanically verified here.

### Upstream status and limits

Local diff only: degree 5–12, one to three coefficient variables over ZZ, optional compatible FLINT backend. Different domains and degrees keep the original path. Forty-eight additional bridge and fallback cases matched stock, including repeated roots; 24 exercised the bridge. Seven targeted existing discriminant/resultant tests pass on each of the FLINT and Python ground backends; full suite and maintainers' preferred domain architecture are untested. A good first step is a human-written benchmark follow-up in #30517, not a duplicate low-degree issue or public agent-authored patch. See [SymPy's contribution policy](https://docs.sympy.org/dev/contributing/ai-generated-code-policy.html). Nothing was posted.

### Reproduce

Python 3.12, mpmath 1.3, python-flint 0.9.0, FontTools 4.69.1, pytest and hypothesis for the existing suite. Run `bash fetch.sh`, then `source ./env.sh` and `python patch_compare.py`. `python bridge_check.py` checks the bridge and fallbacks. `python replay.py test` checks packing; `python replay.py 6x2x3 interp 3` exercises the matched interpolation comparator. `python api_bench.py 6x2x3 packed 3 8` includes conversion back to the SymPy expression. Re-run `lean PackProof.lean` with Lean 4.19.0 and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Data and project source are fetched, not redistributed.
