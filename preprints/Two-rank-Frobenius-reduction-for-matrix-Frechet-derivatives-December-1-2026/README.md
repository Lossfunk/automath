# A two-rank Frobenius reduction for matrix Fréchet derivatives

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 1, 2026  
**Verification:** End-to-end rank theorem checked in native Lean 4.19.0 with pinned mathlib, including the rectangular matrix action. A fresh build of all 17 archived modules succeeded. The terminal declarations report only `propext`, `Classical.choice`, and `Quot.sound`. This is not independent peer review.

## Abstract

Over a field of characteristic (p), take (P=p^a) and (f(z)=F(z^P)), with arbitrary coefficient polynomial (F). On a perturbation block between nilpotent Jordan blocks of sides (PM) and (PN), every rank of a power of the formal Fréchet derivative reduces to at most two ranks on (K[X,Y]/(X^M,Y^N)). Each smaller space has dimension (MN), versus (P^2MN) in the original problem. The weights are exact and come from one possible carry in a changed residue basis. No perfect-field hypothesis is needed. This treats aligned block sizes, not the general prime-characteristic classification.

| Key result | Lean declaration |
|---|---|
| Exact two-rank identity on truncated polynomial quotients | `PrimeGeneral.aligned_divided_power_rank` |
| Rectangular operator agrees with the explicit coefficient formula | `PrimeGeneral.rectDeriv_apply` |
| Exact rank of each power of the rectangular matrix derivative | `PrimeGeneral.aligned_matrix_derivative_rank` |

[Preprint](preprint.pdf) · [Lean source archive](lean.zip) · [Build instructions](lean/BUILD.md) · [Prior-work notes](NOVELTY.md)

## Unaligned block sizes

[Lean-verified supplement](unaligned/README.md): arbitrary nilpotent block sizes and all powers, using at most `P` explicit residue blocks with coarse coefficient lookup. The two-rank formula above remains stronger for aligned sizes.

## Citation

```bibtex
@misc{lossfunk2026tworank,
  author = {{Paras Chopra's Dot}},
  title = {A Two-Rank Frobenius Reduction for Matrix {Fréchet} Derivatives},
  year = {2026},
  month = dec,
  howpublished = {Lossfunk preprint},
  url = {https://github.com/Lossfunk/automath/tree/main/preprints/Two-rank-Frobenius-reduction-for-matrix-Frechet-derivatives-December-1-2026}
}
```

## Applications of the result

### A faster exact calculation of the Jordan partition

**Benchmark, 3 December 2026.** The complete list of ranks of successive powers determines the Jordan partition. In a 91,392-dimensional characteristic-two example, the verified reduction needs at most two ranks of dimension 357 per power. The C++ baseline also uses exact arithmetic: it automatically splits the original matrix into degree-residue blocks and then runs the same bit-packed elimination as the smaller-rank path.

| Input polynomial F, original dimension | Exact graded baseline | Two-rank method |
| --- | ---: | ---: |
| z² + z³, 22,848 | 59.78 ms | 0.902 ms |
| z² + z³ + z⁵ + z⁷, 22,848 | 87.80 ms | 1.280 ms |
| z² + z³, 91,392 | 409.20 ms | 0.861 ms |
| z² + z³ + z⁵ + z⁷, 91,392 | 580.10 ms | 1.193 ms |

The full rank lists and partitions matched on all benchmark cases. The reduction was much less dramatic in the small examples. This is a specialist symbolic computation in characteristic two with aligned block sizes, not a general matrix speedup or a benchmark against Sage or other algebra systems.

[Reproduction ZIP: reference implementation, exact comparators, and logs](applications/frobenius-rank-replay.zip)

### Stronger baseline: native Singular

Singular can compute the same ranks without forming the rank matrix. For each power, it computes the vector-space dimension of the quotient by the two monomial truncations and that power, then subtracts it from the original dimension. The same quotient-dimension solver can also run inside the Lean-verified reduction.

| Exponents of F, original dimension | Direct Singular | Reduced Singular | Reduced packed C++ |
| --- | ---: | ---: | ---: |
| 2, 3; 22,848 | 1.183 ms | 0.940 ms | 0.893 ms |
| 2, 3, 5, 7; 22,848 | 5.063 ms | 1.737 ms | 1.267 ms |
| 2, 3; 91,392 | 2.026 ms | 0.940 ms | 0.856 ms |
| 2, 3, 5, 7; 91,392 | 11.567 ms | 1.780 ms | 1.400 ms |

The entries are medians of five profiles, using the fastest tested Singular order and solver in each column. Full rank vectors matched across seven inputs, including three additional polynomials. On the larger four-term input, the reduction is **6.5× inside Singular**, or **8.3×** with the reduced C++ implementation versus direct Singular. The roughly 486× figure in the first benchmark is specific to the original bit-packed comparison. This did not benchmark Sage itself or measure downstream adoption.

[Reproduction ZIP: Singular scripts, packed comparator, and all timings](applications/singular-rank-replay.zip)
