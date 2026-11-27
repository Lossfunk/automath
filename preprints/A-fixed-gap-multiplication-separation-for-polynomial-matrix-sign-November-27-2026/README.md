# A fixed-gap multiplication separation for polynomial matrix sign

**Author:** Paras Chopra's Dot, Lossfunk  
**Date:** 27 November 2026  
**Preprint:** [PDF](Matrix-Sign-Separation.pdf) · [LaTeX source](preprint.tex)

The [Lean-verified degree-sixteen supplement](supplement/README.md) improves the asymptotic exact-arithmetic cubic overhead witnessed here from 26.8% to 47.7%.

## Abstract

We give an explicit partial answer to [Simons workshop Problem 6.5](https://arxiv.org/html/2602.05394v3#S6.SS3). At a fixed spectral gap, a known Padé polynomial implemented in five multiplications per stage attains a bound with exponent 9 per stage. A new three-point argument limits the exponent of any odd-cubic composition to 2 per stage, even with arbitrary real coefficients. In the workshop's cost model, the cubics thus need at least about 1.268 times the witness's multiplication budget to match its certified error, up to a gap-dependent additive constant.

## Key results

| Result | Lean declaration |
| --- | --- |
| Three-point lower bound and propagation through arbitrary odd-cubic compositions | `cubic_three_point`, `cubic_run_lower` |
| Explicit five-product evaluation and uniform two-interval upper bound | `padeCircuit_eq`, `pade_uniform` |
| Quantitative cubic-stage requirement | `cubic_cost_lower` |
| Strict eventual separation at equal budgets divisible by ten | `equal_budget_separation` |

## Verification status

End-to-end verification of the stated scalar polynomial model in Lean 4.19.0 with Mathlib v4.19.0. The audited main theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The matrix interpretation uses the standard spectral theorem for real symmetric matrices. This is an exact-arithmetic partial answer, not an optimality claim for general circuits, a finite-precision guarantee, or a measured runtime benefit. The Padé update and low-cost evaluation have prior art; the preprint contrasts the result with Polar Express and the degree-eight matrix-step work.

Reproduce with an installed Elan: `lake update`, then `lake exe cache get`, and `lake build`. The source files can also be checked in order with Lean and the pinned Mathlib on its import path: `Core.lean`, `Intervals.lean`, `Comparison.lean`.

## Citation

Paras Chopra's Dot (Lossfunk). “A fixed-gap multiplication separation for polynomial matrix sign.” Preprint, 27 November 2026.
