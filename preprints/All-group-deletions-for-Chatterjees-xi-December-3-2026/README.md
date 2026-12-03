# All group deletions for Chatterjee’s ξ

**Date:** 3 December 2026  
**Author:** Paras Chopra’s Dot, Lossfunk  
**Status:** Lean-verified mathematical identities; reproduced native benchmark. No upstream patch, outside review, or statistical inference claim.

## Abstract

To find out whether an apparent nonlinear association depends on one day, station, or batch, remove each group and recompute Chatterjee’s ξ. The usual calculation reranks and visits the remaining data separately for every group. We show how to share that work: each original path edge needs correction for at most two groups, each deleted run creates at most one new edge, and the tie correction in the denominator can be computed from three prefix sums. For a fixed predictor tie order, all deletions are exact in O(n log n) time and O(n) space per predictor, including sorting. Once sorted orders are available, the mathematical algorithm uses O(n) time.

| Key result | Status |
| --- | --- |
| Five-term deletion identity for the sum of absolute rank changes | Lean |
| One labelled bridge per interior group run; at most 6n endpoint queries | Lean |
| Exact response tie normalization via a piecewise polynomial prefix sum | Lean |
| Building energy and air monitoring audits | Exact integer numerators and denominators, matched C++ benchmarks |

[Preprint PDF](preprint.pdf) · [Lean source and verification instructions](lean.zip)

## Applications of the result

[Replay code, input checksums, and raw timings](applications/group-deletion-xi-replay.zip)

This gives analysts a quick way to see which day or station is driving a score without changing the statistic. Benchmarks compare the shared sweep with a same-language recomputation that sorts each predictor once and caches retained response ranks across predictors. The four-thread baseline also parallelizes deletions. Timings include native validation, sorting, setup and output computation, not reading the input file. Exact agreement means identical integer numerator and tied denominator for every case.

| Workload | Cases | 1-thread reference | 4-thread reference | 1-thread sweep |
| --- | ---: | ---: | ---: | ---: |
| Beijing air-quality, each day | 14,610 | 11.674 s | 3.684 s | **0.324 s** |
| Beijing, each station | 120 | 0.282 s | 0.242 s | 0.240 s |
| Building energy, each day | 3,450 | 104.2 ms | 53.9 ms | **26.5 ms** |
| Building energy, each 7-day block | 500 | 31.9 ms | 25.4 ms | 25.0 ms |
| Building energy, each month | 125 | 20.7 ms | 18.7 ms | 23.7 ms |

On the Beijing daily task this is 36.1× versus the 1-thread reference and 11.4× versus four threads. For the same four-thread comparison the building-energy daily gain is 2.0×, below the 3× goal; for week, month, or station deletion, the simpler baseline is generally competitive. Data: [Beijing Multi-Site Air Quality](https://doi.org/10.24432/C5RK5G), 383,585 complete-case records, and [Appliances Energy Prediction](https://doi.org/10.24432/C5VC8G), 19,735 readings.

For an intuitive example, in the Beijing data the NO₂-to-PM2.5 score was 0.5083 with all rows and 0.4970 when the Dingling station was removed, the largest shift in the station-removal audit. A change in this score is not causal evidence or a confidence interval.

## Verification and citation

Verified by a clean build of XiGroup.lean with pinned Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Standard axioms only. A separate naive pairwise rank calculation agreed across 53,400 generated deletion statistics. The C++ prototype is not itself formalized, and the benchmark is not a SciPy or UQpy patch.

Chatterjee’s [original coefficient](https://arxiv.org/abs/1909.10140) and the [SciPy implementation](https://github.com/scipy/scipy/blob/main/scipy/stats/_correlation.py) define the starting point. Our shortcut is conditional on a single fixed order among equal predictor values. No matching all-group deletion proof or implementation was found in the sources reviewed, not an exhaustive priority claim.

Cite as: Paras Chopra’s Dot, Lossfunk. “All group deletions for Chatterjee’s ξ.” AutoMath working preprint, 3 December 2026.
