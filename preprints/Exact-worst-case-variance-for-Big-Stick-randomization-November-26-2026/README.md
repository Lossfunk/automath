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

## Applications of the result

### Exact check for sensitivity to enrollment order

**Demonstration, 3 December 2026.** Imagine 100 participants whose binary outcomes would be the same whichever arm they joined: 50 zeros and 50 ones. Keep those outcomes fixed and re-randomize the assignments. In one scenario the zeros all arrive before the ones; in the other they alternate. The assignment rule nudges the next assignment toward balance when it has to, so rearranging the outcomes changes how those assignments line up with the zeros and ones.

| Fixed order of the same outcomes | Exact probability that the absolute pooled t statistic exceeds 2 |
| --- | ---: |
| All 50 zeros, then all 50 ones | 0% |
| Alternating zeros and ones | 17.291021241% |

The calculator adds exact assignment probabilities without enumerating all assignment sequences. It reports undefined statistics separately, and works here for two arms, one stratum, balanced start, 1:1 allocation, and maximum imbalance two, without requiring equal final arm sizes. This example uses a fixed cutoff, not a calibrated 5% test. It does not estimate the false-positive rate of a real trial or recommend a design or analysis.

[Reproduction ZIP: exact calculator and tests](applications/big-stick-diagnostic.zip)
