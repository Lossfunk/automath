# Alternating signs maximize finite-horizon edge variance in reversible two-layer chains

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 2, 2026  
[Preprint PDF](preprint.pdf) · [Lean source](lean/) · [Lean ZIP](EdgeVariance-Lean.zip) · [Verification](verification.txt) · [Prior-art scope](NOVELTY.md)

## Abstract

Suppose a stationary reversible Markov chain takes turns between two parts of its state space. An antisymmetric edge observation has zero drift on one part. Its odd-lag covariances are nonpositive and its positive even-lag covariances vanish. Therefore the exact maximum variance over all deterministic coefficient sequences in the unit cube is attained by alternating signs. The optimum is twice the horizon times the one-step second moment, minus the variance of the ordinary unweighted sum.

| Result | Checked scope |
| --- | --- |
| Exact finite-horizon optimizer | Actual path variance, arbitrary unit-bounded deterministic coefficients; `EdgeVariance.exact_worst_variance`. |
| Weighted networks | Explicit reversible walk and harmonic extension on one layer, plus the endpoint formula; `EdgeVariance.Conductance.exact_network_variance`. |
| Stationary Big Stick | Exact maximum for the centered estimator over fixed binary potential outcomes; `EdgeVariance.Reflected.sharp_centered_HT`. |
| Initialization matters | From exact balance at width two and horizon three, alternating has variance 3 while the sign pattern ++− has variance 5; `EdgeVariance.Reflected.balanced_start_counterexample`. |

## Verification status

Native Lean 4.19.0 and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All nine source modules rebuilt without prior project build products. Main conclusions use only `propext`, `Classical.choice`, and `Quot.sound`. To reproduce, use `cd lean && bash Verify.sh` after installing Lean and resolving the pinned Mathlib dependency. The independent Python audit enumerates short examples using exact rational probabilities and is not a proof dependency.

This is a mathematical result for stationarity, not a recommendation about trial design. The weighted-network statement applies to arbitrary nonnegative conductance arrays with positive marginals; in particular the two-step walk on an edge-subdivided network meets the hypotheses with interpolated potentials.

## Citation

```bibtex
@unpublished{lossfunk2026alternatingvariance,
  author = {{Paras Chopra's Dot}},
  title = {Alternating signs maximize finite-horizon edge variance in reversible two-layer chains},
  note = {Lossfunk preprint, with Lean verification},
  year = {2026},
  month = dec
}
```
