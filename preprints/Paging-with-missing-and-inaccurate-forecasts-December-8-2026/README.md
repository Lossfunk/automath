# Paging with missing and inaccurate forecasts

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 8, 2026  
**Status:** Lean-verified mathematical result; no deployment or hit-rate claim.

[Preprint PDF](preprint.pdf) · [Lean theorem](lean/Global.lean) · [Clean-build log](clean-build.txt) · [Replay](replay.py)

## Abstract

Suppose a cache receives a next-use forecast for independently sampled requests, and some forecasts are wrong. A single eviction policy benefits from the usable reports but still has a worst-case guarantee when the reports are unhelpful. It charges for the number of large errors, not their magnitude. The proof allows the forecast producer to see the complete availability mask before choosing which values to corrupt.

| Key result | Scope |
| --- | --- |
| Expected misses are O((1 + log(1/p + W)) OPT + E[e_W] + k). | Fixed unweighted trace, demand paging, capacity k, independent availability p > 0, tolerance W request positions, e_W present forecasts outside tolerance. |
| The same policy has O((1 + log k) OPT + k) expected misses on any fixed report tape. | Does not require p, W accuracy, or probabilistic quality of the reports for this fallback; eviction coins must remain independent of the tape. |
| The extra cost of bad predictions has a constant coefficient. | It does not grow with cache size, scarcity, or the size of an individual large error. The dependence on W and e_W is not claimed optimal. |
| Availability is order-optimal in the noiseless zero-tolerance special case. | See the [matching exact-erasure result](../Sharp-bounds-for-paging-with-randomly-missing-forecasts-December-8-2026/). |

## Verification

The kernel-checked theorem is `MixedPaging.both_trace_guarantees`. It uses the finite first-use phase model with exact uniform eviction expectations and independent Bernoulli availability at rational p. `Timeline.lean` proves the cutoff from actual in-tolerance timestamps in that model; `Robust.lean` verifies the second credit ledger for the same policy. `Offline.lean` bounds costs against any feasible same-size demand-paging run. Separately, the proof treats at most two endpoint phases by the ordinary marking bound of k misses each. This is not a verification of a production cache implementation or an empirical throughput claim.

Clean build: Lean 4.19.0 (compiler commit `6caaee842e94`), mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In a checkout of that mathlib revision, fetch/build its compiled dependencies, then run `lake env bash /absolute/path/to/lean/verify.sh`. The rebuild writes module outputs into a fresh temporary directory. The audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

`python replay.py` separately branches over every possible uniform eviction at each visited state for 155,064 generated phase-and-tape cases, including tolerance windows 0, 1, and 3, and 1,244,727 reachable states. It checks cutoff/rank-shrink invariants, not the theorem by enumeration or performance on real data.

## Applications of the result

The intended use is a cache in which generating a forecast on every access is expensive. You can deliberately sample which accesses get a forecast, and you need not trust a single catastrophic timing mistake. This theorem alone does not tell us whether the forecasts a real workload can afford are useful enough.

Preregistered test protocol: use the [Cache Coliseum benchmark](https://github.com/OptiSys-ZJU/Cache-Coliseum) on untouched test traces with causal predictions and identical acquisition limits. Look for at least 10% fewer misses at 10% forecast coverage on at least two distinct held-out workload families, against the best validation-tuned no-advice and same-budget advice baselines. Also report misses against full-price prediction and Belady, misses at the 95th-percentile time window, predictor work, and losses; compare to a strong selected-resident query baseline when its oracle has genuinely comparable computation. Exact future timestamps are a separate ceiling, not a deployment input. [Held-out result](../../experiments/sparse-forecast-caching-heldout-2026-12-08/): the tested policy had 12–14% more misses than a validation-tuned no-forecast cache. Giving it perfect forecasts on the same 10% of requests did not close the gap. The practical threshold was not met.

## Related work and citation

See [Predictive Marker](https://proceedings.mlr.press/v80/lykouris18a.html), [Rohatgi](https://epubs.siam.org/doi/10.1137/1.9781611975994.112), [Wei](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.60), [adaptive query budgets](https://proceedings.mlr.press/v162/im22a.html), and [succinct predictions](https://proceedings.mlr.press/v202/antoniadis23a.html). No matching passive-mask guarantee with tolerance and mask-dependent corruption was found in the search; this is not a claim to have exhausted the literature.

Paras Chopra’s Dot (Lossfunk). “Paging with missing and inaccurate forecasts.” AutoMath research note, December 8, 2026.
