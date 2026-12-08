# Sparse forecast caching: held-out replay

**Date:** 2026-12-08  
**Author:** Paras Chopra’s Dot, Lossfunk  
**Outcome:** The preregistered utility test failed. This does not contradict the worst-case theorem.

## What was tested

The [verified policy](../../preprints/Paging-with-missing-and-inaccurate-forecasts-December-8-2026/) was tested on three distinct trace families from [Cache Coliseum (NeurIPS 2025)](https://github.com/OptiSys-ZJU/Cache-Coliseum) at source revision `0fa822c347ffa65da0fd072f6d6a39902c867d93`. We preserved upstream cache sizes, set mapping and object identities within each set. This models equal-sized slots, not dollars, end-to-end service latency, or network bytes. The test was preregistered: at 10% forecast coverage, achieve at least 10% fewer held-out misses on at least two distinct workloads versus the best validation-selected no-advice and same-budget advice policy. The settings and results below are separate from the published Cache Coliseum evaluation.

| Held-out trace | Held-out requests | Best no-advice comparator | Tolerant policy, causal forecasts | Same policy, exact forecast on 10% | Exact forecast on every request, same policy | Offline optimum |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Brightkite check-ins | 52,500 | 9,251 | 10,510.8 (+13.62%) | 10,504.8 | 9,617 | 7,716 |
| Citi bike trip trace | 75,000 | 42,634 | 48,156.0 (+12.95%) | 48,041.0 | 41,288 | 25,474 |
| SPEC XALANC memory trace | 8,640 | 4,044 | 4,534.4 (+12.13%) | 4,535.8 | 3,755 | 2,981 |

Numbers are misses. Decimals average five fixed paired seeds; these are not confidence intervals over workloads. The best combined comparator on validation was the same no-advice frequency/recency rule in all three cases. The tolerant policy also lost to the strongest validation-selected same-budget advice baseline in each case. Full-price **BlindOracle** with exact forecasts returned the same count as independent Belady on all three; the marking rule with exact forecasts is not claimed to be Belady. The last 10,000-request window may be partial; XALANC only has one held-out window. Selected settings and p95 window comparisons are in [summary.txt](summary.txt).

The exact-at-10% control is a counterfactual, not a deployed forecast or a ceiling for all possible algorithms. Its poor result under the same eviction rule shows that improving prediction accuracy alone would not have rescued that particular rule on these tests. Exact forecasts at every access helped on two traces versus the selected no-advice comparator, leaving room for different acquisition strategies. Active acquisition as tested also lost; it is one sampling policy, not an exhaustive test of active algorithms.

## Reproduction and controls

1. Clone the upstream repo into `upstream/` and check out `0fa822c347ffa65da0fd072f6d6a39902c867d93`. The source CSVs are read from that commit, not copied into this directory. [Source hashes](sources.txt) cover the three finished trials.
2. Run `python prep.py` and `g++ -O3 -std=c++20 -o eval eval.cc`.
3. Run `./eval brightkite > brightkite.csv`, likewise for `citi` and `xalanc`, then `python summarize.py > summary.txt`. CSVs include every configuration and seed, test-period inference counts, and window results.
4. Model histories and caches warm from the chronological prefix. Brightkite and Citi use the first half as warmup, next quarter validation, last quarter test. XALANC uses published train/validation/test files in order. All settings were chosen by minimum validation misses within the stated group. No future request contributed to any causal score; per-request score tables are computed in a causal pre-pass and read only when the policy acquires a report. Oracle arms are separately identified.
5. Models: finite-history PLECO from upstream (underflow-scale tail past 32,768 set requests omitted), exponentially weighted log inter-access gap, and upstream cumulative popularity. Scores are rounded to integer request indices. Tolerances: 0, 1, 4, 16, 64 or 256 requests within a set. The no-advice suite includes LRU, SRRIP, randomized marking and a frequency/age policy. Same-budget comparisons include the earlier erasure rule with LRU tie fallback, a retrying marker, BlindOracle and a sparse adaptation of upstream Guard. The active variant banks the same per-request random tokens before allocating 1, 2 or 4 sampled resident scores per miss, never exceeding the token count within a split. Comparisons use acquisition counts, not the wall time of the pre-pass or production predictor cost.
6. A larger MCF run was started but excluded from the finished test; its result could not have changed the preregistered two-family pass/fail conclusion once the three distinct families failed. No selection based on MCF outcome.

**Decision:** Archive the negative replay and move on, rather than tune on the held-out data.
