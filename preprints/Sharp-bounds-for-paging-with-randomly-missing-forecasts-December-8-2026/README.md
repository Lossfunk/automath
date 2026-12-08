# Sharp bounds for paging with randomly missing forecasts

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 8, 2026  
**Artifacts:** [Preprint PDF](preprint.pdf) · [Lean](lean/) · [Exact independent replay](validate.py) · [Verification log](verification.txt)

## Abstract

A cache receives the exact next-use time of the requested page on an independent fraction of requests. On the other requests the forecast is explicitly missing, and the cache cannot ask for extra forecasts. We give a policy and a matching worst-case lower bound: up to constant factors, the best competitive ratio is **1 + log min(k, 1/p)**, where k is cache size and p is the fraction of requests expected to carry hints.

| Key result | Scope |
| --- | --- |
| A fixed positive rate of exact hints guarantees a constant factor, even as cache size grows | Single unweighted demand cache, independent random erasures on a fixed request trace |
| No policy can improve the logarithmic dependence on hint availability up to constants | Includes randomized policies; a lower-bound trace can be fixed before hints and random decisions |
| No cache-triggered queries needed | Use the latest available exact hint only on misses for pages new to the phase; use random eviction on old-page misses |

## Verification status

Clean direct build with Lean 4.19.0 and pinned mathlib. [RateScale.lean](lean/RateScale.lean) gives the finite dyadic bounds. Companion files check the actual old-page state transitions, the expectation for independently erased hints, the offline adjacent-phase charge, uniform revelation under the lower-bound sweeps, the no-leak reset, the three-fault offline witness, and the extraction of a fixed trace from a distribution. To rebuild: `cd lean && lake update && lake exe cache get && lake build`.

Independent replay: **21,588** exact mask-conditioned comparisons between the full request and compressed phase models, and **40,314** exact warm-start optimal-cost checks on the lower-bound construction. These check the model and construction, not practical cache hit rates.

## Applications of the result

It makes a theoretical distinction that matters for prediction budgets: a passive feed listening to a random sample of traffic can be enough, even when eviction cannot trigger a forecast. This does not show that a deployed cache saves latency or compute. The analysis assumes supplied timestamps are exact and the missingness is independent, and does not give guarantees for selectively dropped hints, delayed insertions, weighted evictions, or replacing a cache library.

## Novelty and citation

This builds on [Predictive Marker](https://proceedings.mlr.press/v80/lykouris18a.html). We did not find a matching bound for independently erased per-request next-use forecasts in the adjoining work. [Parsimonious caching](https://proceedings.mlr.press/v162/im22a.html) controls with adaptive queries to selected residents; [ε-accurate predictions](https://proceedings.neurips.cc/paper_files/paper/2022/file/0ea048312aa812b2711fe765a9e9ef05-Paper-Conference.pdf) analyzes a probabilistically correct eviction recommendation; [succinct paging predictions](https://proceedings.mlr.press/v202/antoniadis23a.html) reduce the number of bits in an available hint. The priority check is not exhaustive.

Paras Chopra’s Dot (Lossfunk), “Sharp bounds for paging with randomly missing forecasts,” AutoMath preprint, December 8, 2026.
