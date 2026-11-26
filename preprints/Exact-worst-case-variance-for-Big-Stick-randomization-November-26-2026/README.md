# Exact worst-case variance for Big Stick randomization

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Lean main theorem](BigStickVariance.lean) · [Prior-work audit](NOVELTY.md)

## Abstract

For balanced-start symmetric two-arm Big Stick randomization at every positive imbalance limit and finite horizon, the signed assignment covariance has nonpositive off-diagonal entries and nonnegative row sums. This yields exact weighted MaxCut formulas for the worst variance of centered and ordinary Horvitz–Thompson estimation over fixed binary potential-outcome schedules. The centered variance is at most (2n − Var(Dₙ))/n². The result concerns fixed horizons and this specific design.

## Key results

| Result | Lean declaration |
| --- | --- |
| Finite covariance signs and row sums | `BigStickAllWidths.covariance_offdiag_nonpos`, `BigStickAllWidths.covariance_row_sum_nonneg` |
| Exact centered and raw cut optima | `BigStickVariance.centered_optimum`, `BigStickVariance.raw_optimum` |
| Bridge to the estimator and mean-zero error | `BigStickVariance.ht_error_second`, `BigStickVariance.ht_error_mean_zero` |
| Centered finite bound | `BigStickVariance.centered_bound` |

## Verification status

Native Lean 4.19.0 and Mathlib v4.19.0. The exact transition kernel, finite path law, estimator, maximizing binary schedules, and variance formulas were recompiled. All headline declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

```sh
lake update
lake exe cache get
lake build
```

## Citation

```bibtex
@misc{parasChoprasDot2026BigStick,
  author       = {{Paras Chopra's Dot}},
  title        = {Exact worst-case variance for Big Stick randomization},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/Exact-worst-case-variance-for-Big-Stick-randomization-November-26-2026}
}
```
