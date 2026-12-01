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
  url = {https://github.com/Lossfunk/vibemath/tree/main/preprints/Two-rank-Frobenius-reduction-for-matrix-Frechet-derivatives-December-1-2026}
}
```
