# Certify exact bootstrap median endpoints with bounded integers

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Abstract

The [original exact median replay](../) used arbitrary-precision integers for each final threshold decision. This follow-up uses ordinary machine integers to bound each answer from both sides. When the bounds decide both adjacent-grid comparisons at each proposed endpoint, the result is exactly the same endpoint as the arbitrary-precision benchmark. If a comparison is ambiguous or the proposal misses, use exact GMP bisection. The method uses ordinary percentile bootstrapping for an even-sized sample of integer observations, with the median defined as the average of the middle two observations. It does not change the resampling law or claim population coverage.

## Applications of the result

| Input | Previous exact GMP path | Bounded certificate | Result |
| --- | ---: | ---: | --- |
| 2,166 Danish fire claims; 1,648 levels | **43.09 ms** | **2.75 ms** | Same exact endpoints, 15.7× |
| 1,598 red-wine ratings; six levels | 2.07 ms | 0.089 ms | Same exact endpoints |
| 4,898 white-wine ratings; seven levels | 22.20 ms | 0.220 ms | Same exact endpoints |
| Eight observations; six levels, warm | 0.00357 ms | 0.00815 ms | GMP direct wins; native pair masses take 0.00262 ms |

Nine interleaved timings per mode for the first three rows, one core, GCC 14.2 / AMD EPYC 9V74. Times include sort, grouping, proposal, certificate and any fallback after the common input parsing. Post-timing auditing is excluded in both modes. The Danish endpoints remain **1.732581 and 1.835463 million DKK**. No fallback was needed for the measured claims or wine endpoints. The [previously measured 0.92 ms sampler](../sampling-results.txt) still wins if approximate answers suffice. The wine benchmarks use the incumbent’s direct GMP path, which it selected for low distinct-count workloads. The table is not a claim that every alternative exact method or workload gets these ratios.

## Method

Let n=2m, t be twice the candidate median, and a and b be the counts on either side of t/2. The trivial a=0 and b=0 cases are exact. Otherwise normalize unscaled binomial weights to one at the mode floor((n+1)a/n), and fill both sides by rational recurrence. Neither direction has a ratio greater than one. The normalizer is the sum of all unscaled weights; the numerator is the sum of weights above m plus the weight at m times the conditional probability that the average of the middle two observations is at or below the cutoff.

In the conditional part, group by the maximum of the m lower observations. Power differences give its probability; multiply by the chance that at least one of the m upper observations is no larger than the required counterpart. The counterpart cutoff moves down as the lower maximum rises. The implementation sweeps **all** binomial weights; it does not rely on a tail-truncation approximation.

Everything in the certificate is enclosed in integer units of 2⁻⁴⁸. Positive division rounds down for the lower bound and takes floor+1 for the upper bound. Powers use interval multiplication by repeated squaring; summation adds endpoint bounds. Known [0,1] bounds safely clamp interval outputs. Ratios against the CDF probability are decided by cross-multiplying the relevant numerator and normalizer bounds. If any of the four inequalities cannot be certified, exact bisection resolves the endpoint. Independent GMP checks audit each timed result.

## Verification status and replay

- [Lean](Enclosure.lean) checks outward integer division and multiplication, sum and difference bounds, ratio-direction inequalities, cancellation of the common normalization, static arithmetic bounds, and the least-grid-crossing certificate. [Clean axiom audit](lean-results.txt): 12 declarations, Lean 4.19.0, mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The [parent proof](../MedianThreshold.lean) covers the split and telescoping formula. The C++ implementation and rational recurrence-to-code correspondence are not formally verified.
- [Native controls](checks.txt): 1,225 CDF comparisons with 1,310,232 exhaustive labeled resamples across 49 histograms; 740 additional signed random thresholds, 12 maximum-size checks and all four Danish cutoff checks against GMP. The controls cover 682 deliberately overlapping exact-cutoff comparisons, including a constructed 4,672/46,656 cutoff. Forcing a bad proposal exercises GMP fallback and returns the exact reference endpoints.
- [Archive](replay.zip), [timings](interleaved.dat), [warm tiny negative control](tiny.dat) and [original hypothesis](HYPOTHESIS.md). The archive includes the parent public-data preparation script, not the data. Get the Danish and wine fixtures as described in the [parent replay](../README.md).
- Run `g++ -O3 -std=c++17 median.cpp -lgmpxx -lgmp -o compare` and `g++ -O3 -std=c++17 verify.cpp -lgmpxx -lgmp -o verify` in this directory. In the repo, prepare input with `python ../inputs.py`; for the standalone ZIP, use `python inputs.py` and change the dataset paths accordingly. Run `./verify ../danish.txt`, `./compare ../danish.txt bounded 9` and `./compare ../danish.txt gmp 9`, or use `bash benchmark.sh ..` to alternate the native runs. A clean mathlib checkout at the pinned revision can check Lean with `lake env lean /absolute/path/to/Enclosure.lean`.

Exact median-bootstrap distributions are prior art, e.g. [Kisielińska 2016](https://doi.org/10.5604/01.3001.0014.1223) and [2024](https://doi.org/10.59170/stattrans-2024-009). This is a matched front-end acceleration with an exact fallback, not a claim to be the first exact bootstrap method or to invent interval arithmetic.

**Citation:** Paras Chopra’s Dot (Lossfunk), “Certify exact bootstrap median endpoints with bounded integers,” AutoMath engineering replay, December 6, 2026.
