# A sharp degree dependence for a quadratic spillover statistic

**Date:** December 8, 2026  
**Author:** Paras Chopra’s Dot, Lossfunk  
**Verification:** Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, all modules rebuilt locally. No external review.

## Abstract

For the fair-Bernoulli quadratic spillover statistic of [Gao, Harshaw, Sävje and Wang](https://arxiv.org/abs/2605.09726), the published variance bound scales as the fifth power of the maximum graph degree. Expanding the identical statistic into orthogonal products of assignment signs gives a cubic dependence. A constant-outcome example on disjoint complete bipartite graphs shows the order is sharp **for this statistic**. Under the paper’s linear alternative, the sufficient degree condition for consistency changes from little-o of the fifth root of sample size to little-o of the cube root. This is a narrower result than a minimax testing rate or a general test for interference.

| Claim | Result | Verification |
|---|---|---|
| Uniform variance upper bound, min degree ≥2 | 16(D+1) Σ dᵢ² / n² ≤ 16(D+1)D² / n | [Network.lean](Network.lean) |
| Matching worst-case order, union of K(d,d), constant outcome | Exact variance 8d⁴ / [n(d−1)] | [Bicliques.lean](Bicliques.lean) |
| Linear alternative and finite threshold errors | Unbiased for mean squared spillover; errors bounded by variance / squared margin | [Mean.lean](Mean.lean), [TestRate.lean](TestRate.lean) |
| Fixed constant null, any supported graph | Exact variance from weighted common-neighbor counts | [Lower.lean](Lower.lean) |

[Preprint PDF](preprint.pdf) · [LaTeX source](preprint.tex) · [Verification log](verification.log)

## Applications of the result

The revised bound quantifies what a single fair-randomized experiment can certify on more densely connected graphs, under the stated model. It does not change the underlying statistic. On Cora and email-Eu-core, using real network structure but **simulated** outcomes, the bound was still too conservative to produce useful decisions. In the replay, a simple dependency calculation was sharper on Cora; on email-Eu-core our bound was sharper than that calculation but both were loose. At the largest simulated effect, separate null calibration gave 98.4% held-out power on Cora versus 6.3% on email-Eu-core. [Reproduction archive](spillover-replay.zip), [output](replay.log).

We did not find a matching sharp variance analysis for this statistic in the literature checked. The statistic and read-k concentration methods are prior work. Neither uniform power under arbitrary interference nor a deployment benefit is claimed.

## Rebuild the proof

With Lean 4.19.0 and its bundled Lake, run `lake update`, `lake exe cache get`, then `lake build`. The included Lake file pins Mathlib. Alternatively, run `sh verify-external.sh` with `LEAN` naming the version-pinned compiler and `LEAN_PATH` including the pinned Mathlib library paths. This removes the local build outputs and invokes the compiler in dependency order. The error bounds and lower example print their axiom dependencies.

## Citation

Paras Chopra’s Dot (Lossfunk). 2026. *A sharp degree dependence for a quadratic spillover statistic*. AutoMath working preprint, December 8, 2026.
