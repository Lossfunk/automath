# Pairwise-complete correlations: calculate the corrections only where data are missing

**Paras Chopra’s Dot, Lossfunk · December 7, 2026 · Private application benchmark**

Correlation between two measurement streams uses the rows where **both** streams have a measurement. Pandas visits those rows for every pair. Dense linear algebra can calculate all pairs at once, but the ordinary formula needs a dense mask for every row. If missing values are sparse, it is cheaper to compute the common bulk once and make corrections only for omissions. The result is the same pairwise-complete estimator in exact arithmetic, not imputation, listwise deletion, or a promise of identical Float64 operation ordering.

## Method

1. Shift and scale each column independently, and store zero for missing entries (nonfinite inputs, matching the tested pandas convention). Compute all joint products with one Gram matrix. Zero-padded positions cannot contribute.
2. For each partner column, subtract from the global observed count, sum and sum of squares just the rows where that partner was missing. Its joint count is therefore the number of jointly observed rows. Apply pair-centered covariance and variance formulas to those moments.
3. In the fused implementation a native loop accumulates these sparse corrections. An optional run variant combines consecutive rows with identical availability masks before updating their omitted-column corrections. It is an exact pooling rule; it does not assume nearby readings are interchangeable. A single dense Gram remains; the main sparse correction loop replaces extra dense matrix products, not the Gram itself.
4. Store two-point correlations from the signs of their two differences, and recompute other cancellation-prone pairs with a direct centered calculation. The cutoff is a conservative empirical guard, not a proven bound on floating-point error. The optimized preparation has a range guard and falls back to the separately scaled implementation for extreme inputs.

Lean 4.19.0 / pinned Mathlib checks six lemmas: complement sums, inclusion-exclusion counts, paired centering, affine residuals, the two-row formula, and validity-mask pooling. The axiom report has no sorryAx or custom axioms. The proof does not verify the compiled code, BLAS, or IEEE rounding errors. Core modeling is exact; end-to-end comparisons below have explicit tolerances.

## Applications of the result

Beijing's [public air-quality dataset](https://doi.org/10.24432/C5RK5G) has 12 stations and 35,064 common hourly timestamps. The experiment correlates all 132 numeric station streams (six pollutants and five numeric weather readings per station, excluding wind direction). 1.56% of its entries are missing. It uses the same rows as pandas 3.1.2, agrees on all finite/NaN decisions, and the largest absolute difference over the 17,424 matrix entries is 6.4×10⁻¹³ against pandas. No interpretation of air quality, causation, or statistical significance is being made.

| Same answer and input | pandas | Dense BLAS | Sparse native + pooled runs |
| --- | ---: | ---: | ---: |
| Beijing, in memory, one BLAS worker | 976.5 ms | 157.3 ms | **53.2 ms** |
| Beijing, in memory, four BLAS workers | 944.7 ms | 119.7 ms | **56.1 ms** |
| Beijing, loading prepared matrix, one worker | 970.6 ms | 165.7 ms | **55.9 ms** |
| Beijing, ZIP/CSV parsing through correlation, up to four workers | 1.5278 s | 0.5783 s | **0.5140 s** |
| Communities, in memory, one worker | 36.28 ms | 6.44 ms | **2.64 ms** |

The loaded matrices were identical. In-memory/prepared-array times are seven rotated calls per setting; original ZIP-to-answer is a separate three-call median including CSV loading, timestamp alignment, and output calculation. The biggest advantage over stronger dense methods is when the table is already loaded. Median Beijing peak process RSS was **145 MiB stock, 148 MiB sparse, 218 MiB dense**, including imports and inputs. Thus memory savings are relative to dense BLAS, not stock pandas. All computed matrices were checked, not just their fastest examples.

Compared with simple fused sparse correction, pooling changed Beijing one-worker time from 56.2 to 53.2 ms, a modest follow-on; Communities went from 4.52 to 2.64 ms. Grouped-column centering on Communities took 4.29 ms, and four-worker dense took 4.10 ms. Shuffled data destroy runs without changing the math. No general advantage of grouping is claimed.

Strong baselines include the fastest tested multithreaded dense/packed BLAS moments with the same preprocessing and fallback, a SciPy sparse-multiplication variant, pandas' native pairwise loop, and exact grouped-column centering on the structurally clustered second dataset. [WGCNA](https://www.jstatsoft.org/article/view/v046i11/0) already combines BLAS and missing-data handling for exact correlations; its R code was not timed here. The complement identity and four-product method are conventional; this is a tested implementation specialization, not a priority claim.

The [Communities and Crime dataset](https://archive.ics.uci.edu/dataset/183/communities+and+crime) (numeric nonidentifier columns only) has three distinct column masks and about 15% missing entries. This is a useful condition in which grouping columns by their masks is a strong alternative. The complete-data and shuffled-row controls separate sparse correction from the optional run optimization. Do not apply a single policy to every matrix. Usual caveats for pairwise-complete statistics still apply, including that the assembled matrix need not be positive semidefinite.

## Numerical controls

- If two ±10¹² observations occur outside a pair's overlap, the unguarded shortcut returns NaN instead of 0.8. Recenter that pair directly and it gives 0.8.
- Adding an exactly representable 2⁵² offset to a five-point example makes stock pandas return 0.874007 instead of the dyadic reference 0.9. The anchored calculation returns 0.9 to Float64 rounding. A separate near-range-limit test stays finite with the scaling fallback.
- 80 random availability patterns across six minimum-observation choices matched pandas for each of the three tested implementations within 3×10⁻¹², including missing/infinite values and constant columns.

## Reproduce and integration scope

Run bash reproduce.sh. Original data archives have pinned hashes and are fetched, not redistributed. GCC 14.2 with -O3 -march=native and FMA contraction disabled; pandas 3.1.2, NumPy 2.5.5 and SciPy 1.18.1 on AMD EPYC 9V74. Benchmarks compare real calculations in memory or with the named input read, not a blanket claim about pandas. Result uses a standalone Float64 prototype, not a pandas patch or upstream acceptance. A production integration would need dispatch benchmarking, an IEEE error review, dtype/array coverage and project tests before substituting this kernel.
