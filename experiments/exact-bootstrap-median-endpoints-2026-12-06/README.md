# Exact bootstrap median endpoints without a list of central pairs

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

**Use:** Obtain the two endpoints of the two-sided 95% empirical percentile-bootstrap interval for a one-sample median. Assumes even sample size, IID resampling with replacement from the specified data, and the mean of the two middle observations. An endpoint is the least support value whose CDF reaches the requested probability. This is not a BCa or basic interval, a Monte Carlo sample quantile, or a population coverage claim.

## Application results

**Follow-up:** [Bounded-integer verification](bounded/) cut the exact claims endpoint time from **43.09 to 2.75 ms** in a matched rerun, with exact GMP fallback for ambiguous comparisons. The table below preserves the original baseline measurements.

| Input | Direct exact inversion | Propose then certify exactly | Enumerate support then certify | Native exact pair masses |
| --- | ---: | ---: | ---: | ---: |
| 2,166 Danish fire claims, 1,648 distinct rounded amounts | 407 ms | **42.9 ms** | 102.9 ms | 12.48 s |
| 1,598 red-wine ratings, 6 distinct | 1.94 ms | Same as direct | Same as direct | 2.95 ms |
| 4,898 white-wine ratings, 7 distinct | 20.5 ms | Same as direct | Same as direct | 35.8 ms |
| Eight integer observations, six distinct | 0.0038 ms | Same as direct | Same as direct | **0.0026 ms** |

The claims endpoints matched at **1.732581 and 1.835463 million DKK**, using the first 2,166 claims rounded to integer DKK as a workload fixture. The exact CDF certified both ends with **four threshold calls**, visiting **2,893** nonzero correction terms. Enumerating all possible ordered pairs of middle values generates **1,358,776** candidate entries before sorting. The strong shared-code control already uses fast guesses and the same exact certificate; removing only the pair-support construction made it **2.4× faster**. The 12.48-second baseline implements the published explicit pair-mass route with native GMP, compact sorted indices, reused integer powers, and accumulates only the two outer tails. It is not the speed of proprietary software or a lower bound for exact algorithms.

A stock SciPy 9,999-draw percentile bootstrap took **263 ms** on claims; an optimized sampler that simulates only the two middle order statistics took **0.92 ms**. The sampler estimates the endpoints and can be much faster if uncertainty is acceptable. On a separate deliberately chosen fixture of nine 5s, three 6s and four 7s, the exact upper endpoint is 6.5; 9,999 replicates give an interpolated upper endpoint ≤6 about **45.08%** of the time. This is a fixed-input calculation, not an estimate of how often this occurs. The sampler draws adjacent order statistics of a uniform sample via beta variates, maps them through the empirical quantile function, and computes the sample percentile; it does not need to generate the other order statistics.

## How it works

For a median cutoff z, count how many of the 2m draws are at most z. More than m guarantees the median is at most z; fewer than m rules it out. With exactly m, group assignments by the largest value a in the lower half. The upper half succeeds if its smallest draw is at most 2z−a.

Let C_i be the count of observations at or below distinct sorted value v_i, treating the count before the first value as zero. Let q be the count of distinct values at most z, and j(i) the count at most 2z−v_i. Using 1-based value indices and C_0=0, the borderline count for each i≤q is

    choose(n,m) * (C_i^m - C_(i-1)^m)
                * ((n-C_q)^m - (n-C_j(i))^m).

The second threshold only moves down as a rises. This takes one linear scan of the distinct values per cutoff plus the binomial tail. All counts use arbitrary-precision integers. On an integer grid, medians are on the half-integer grid. The fast mode first guesses endpoints in floating point, then checks the CDF exactly at each proposed endpoint and its predecessor. If either bracket fails, it falls back to exact bisection. A guess never decides the output by itself.

## Verification and reproduction

- [Lean](MedianThreshold.lean) checks the middle-pair split, telescoping grouped sums, and the endpoint certificate from monotonicity. Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`; [axiom audit](lean-results.txt). This is not formal verification of the C++ code, GMP, or floating guesses.
- [Exhaustive control](check.cpp) checks 1,225 exact CDF values across 49 tiny histograms, enumerating 1,310,232 labeled resamples; checks pair and direct intervals on all fixtures. Both native modes also independently check the exact CDF brackets of each measured result.
- [ZIP](replay.zip). From this directory run `python inputs.py`, `g++ -O3 -std=c++17 median.cpp -lgmpxx -lgmp -o median`, and `g++ -O3 -std=c++17 check.cpp -lgmpxx -lgmp -o check && ./check`. Run `./median danish.txt certified 7` and substitute `direct`, `support-certified`, or `pairs` for the other paths. [Native replay](native-expanded.txt), [long pair baseline log](native-results.txt). Timings include sort/grouping and all internal certification after input parsing, on one core, GCC 14.2.0 / AMD EPYC 9V74. Three runs for the slow all-pair control, seven for others.
- Run `python sampling.py` with NumPy 2.5.5 and SciPy 1.18.1 for five runs per sampler. [Sampler replay](sampling-results.txt). These are separate accuracy and speed comparisons, not same-answer baselines.
- Data: [evir Danish fire claims](https://search.r-project.org/CRAN/refmans/evir/html/danish.html), sourced from a checksummed Rdatasets CSV; [UCI Wine Quality](https://archive.ics.uci.edu/dataset/186/wine+quality), Cortez et al., CC BY 4.0. The Danish series is a workload replay, not a recommendation to use IID resampling on that series.

**Prior art:** [Kisielińska 2016](https://doi.org/10.5604/01.3001.0014.1223) and [Kisielińska 2024](https://doi.org/10.59170/stattrans-2024-009) develop exact bootstrap inference for even medians and adjacent order statistics, and discuss the cost of sorting realizations. This is a matched implementation and a direct endpoint shortcut, not a first exact bootstrap method or an upstream improvement.
