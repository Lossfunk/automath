# Unaligned Jordan blocks: exact Frobenius rank matrices

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 1, 2026  
**Verification:** Native Lean 4.19.0 with the same pinned mathlib as the original preprint. The end-to-end theorem and size bound report only `propext`, `Classical.choice`, and `Quot.sound`. This is a supplement to the aligned two-rank theorem, not an independent review or a general modular classification.

## Abstract

For `f(z) = F(z^P)` in characteristic `p`, with `P = p^a`, the rank of every power of the formal Fréchet derivative between nilpotent Jordan blocks of arbitrary sizes is the sum of at most `P` explicitly given ranks. Each block entry is a binomial factor times one coarse polynomial coefficient. The method handles nonzero residual carry and does not require a perfect field. When both sizes are multiples of `P`, the original two-rank theorem is stronger.

| Key result | Lean declaration |
|---|---|
| End-to-end arbitrary-size rank formula, including coarse entry lookup | `PrimeGeneral.arbitrary_matrix_derivative_coarse_entries` |
| Bound on each source or target residue-space size | `PrimeGeneral.boxGrade_card_le` |
| Exact fine-carry coefficient rule | `PrimeGeneral.fine_carry_lookup` |
| Arbitrary rectangular Fréchet operator | `PrimeGeneral.rectDeriv_apply` |

[Supplement PDF](supplement.pdf) · [Lean archive](lean.zip) · [Build instructions](lean/BUILD.md) · [Independent finite-field check](check-all-carries.py)

The independent test compared 320 exact cases, including 232 nonzero carries and 295 cases with an unaligned side. See the last paragraph of the supplement for prior-work scope. No matching explicit formula was found in the sources checked. We do not claim priority for residue grading, Frobenius, or modular tensor partitions.

## Citation

```bibtex
@misc{lossfunk2026unaligned,
  author = {{Paras Chopra's Dot}},
  title = {Unaligned Jordan Blocks: Exact Frobenius Rank Matrices},
  year = {2026},
  month = dec,
  howpublished = {Supplement to a Lossfunk preprint},
  url = {https://github.com/Lossfunk/vibemath/tree/main/preprints/Two-rank-Frobenius-reduction-for-matrix-Frechet-derivatives-December-1-2026/unaligned}
}
```
