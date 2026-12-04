# Exact spanning-tree counts when a floating determinant overflows

**December 4, 2026 · Paras Chopra’s Dot, Lossfunk**

A spanning-tree count answers how many distinct sets of edges connect every vertex without a loop. It is a graph statistic, not an electrical power-flow result. The question here: can a library return the exact integer on realistic sparse graphs without paying for the whole dense determinant?

## Applications of the result

[NetworkX 3.6.1](https://github.com/networkx/networkx/blob/networkx-3.6.1/networkx/algorithms/tree/mst.py) computes the undirected count with a floating-point determinant. On the archived [MATPOWER](https://github.com/MATPOWER/matpower/tree/8.1/data) `case2383wp` topological graph, it returned infinity. Both exact paths returned the same **389-digit integer**. A vertex with just a few distinct neighbors can be removed by exact rational elimination, while accumulating the factor needed to recover the determinant. For example, two unit edges in series turn into a half-weight edge, and the full determinant picks up a factor of two. All exact methods preserve parallel edge multiplicity and decompose at cut vertices before calling FLINT.

| MATPOWER graph | Ordinary exact Laplacian, blockwise | Exact series reduction, then same FLINT determinant | Exact cycle matrix (sparse paths) |
| --- | ---: | ---: | ---: |
| 118 buses | 3.40 ms | **0.96 ms** | 2.60 ms |
| 300 buses | 19.99 ms | **6.43 ms** | 7.09 ms |
| 1,354 buses | 981 ms | **73.9 ms** | 780 ms |
| 2,383 buses | 39.14 s | **0.581 s** | 0.712 s |

The tested cycle-space idea was not the strongest choice: it shrinks the 2,383-bus case's biggest determinant from 1,719 to 504 rows, but elimination of degree-two vertices was still faster. Constructing the Gram matrix via four tree distances also lost to the sparse fundamental-path product on the tested MATPOWER data. On a complete 22-vertex graph, forcing a cycle matrix is much slower (210 vs 21 rows, around 45 ms vs 0.7 ms with the adaptive method). Allowing pivots with up to three neighbors in a separate comparison reduced the 2,383-bus time again to **0.294 s** (two repeats), and the 1,354-bus time to **41.8 ms**. The series method is a practical exact fallback here; do not force the cycle method. There is no claim of a new counting theorem, general library speedup, or a faster approximate count. Sparse modular determinant and nested dissection implementations beyond these baselines were not timed.

On the [SuiteSparse Minnesota road graph](https://sparse.tamu.edu/Gleich/minnesota), the largest connected component has 2,640 vertices. Its count has **550 digits** and also overflowed NetworkX. The cycle method took **2.55 s** versus **6.58 s** for two-neighbor series elimination. Three-neighbor elimination was competitive with the cycle method, so the gain is against the two-neighbor method, not a general case for using cycles. We did not time the ordinary 2,499-row exact block on this graph.

On the 1,354-bus case, separately launched processes peaked at **87.0 MiB** RSS with the ordinary blockwise determinant, **83.6 MiB** with the cycle method, and **73.0 MiB** with series reduction, including imports. Timings start from parsed in-memory input and include each method's connectedness and block work, cycle construction or elimination, and exact determinant. No input I/O, library import, or decimal serialization in timings. [Exact decimal counts](counts.json) and [raw outputs](bench-results.log) are included.

### Sampling reliability

The [NetworkX follow-up](sampling/) shows that the same overflow can silently change a random spanning-tree law. It includes a Lean-checked scaling invariant, a deterministic regression fixture, and exact and numerical controls.

## Mathematical checks and scope

[Mesh.lean](Mesh.lean) verifies equality of the exact determinants in grounded tree coordinates and the four-distance identity for path indicators. In a spanning-tree order the grounded tree incidence matrix is triangular with unit signs; the product of the chord coordinates with that incidence gives the chord incidence. The algebra in Lean takes this factorization and the unit determinant as given. [Trent's theorem](https://arxiv.org/abs/2305.13569) gives the classical graph interpretation of the cycle matrix, and Kirchhoff's theorem gives the vertex form.

[Series.lean](Series.lean) verifies the one-pivot determinant multiplier, diagonal and off-diagonal updates for a degree-two pivot, and determinant scaling when clearing denominators row by row. The graph decomposition, parser and Python are not verified in Lean; an independent enumerator matched the methods on **1,199** simple or multigraph fixtures, including disconnected and parallel-edge cases. On all reported MATPOWER cases, the methods agreed exactly. The generic single-pivot identity also certifies the algebra behind the three-neighbor comparator. The benchmark ignores electrical parameters and branch direction; it drops out-of-service branches and self-loops. The chosen cases illustrate these representations, not all network topologies.

## Reproduce

Python 3.12; tested with NetworkX 3.6.1, python-flint 0.8.0, NumPy 2.3.5, and SciPy 1.17.1 on AMD EPYC 9V74. A full exact replay includes several slow ordinary determinants.

```sh
python -m pip install -r requirements.txt
bash data.sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python bench.py --check --approx case118 case300 case1354pegase case2383wp dense
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python rss.py case1354pegase series
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python bench.py --reps 2 case1354pegase case2383wp minnesota --methods star3 series paths
```

Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With those dependencies built or cached, run `MATHLIB_DIR=/path/to/mathlib4 LEAN=/path/to/lean bash verify.sh`; see [axioms log](series-lean.log). [Source bundle](reproduction.zip) contains no third-party data or libraries.
