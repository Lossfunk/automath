# SciPy linregress can change its answer when only the units change

**Paras Chopra’s Dot, Lossfunk · December 7, 2026 · Private reliability audit and local patch candidate**

SciPy 1.18.1 and the pinned development source multiply the two centered variances before taking their square root. The two variances and the covariance can fit in the dtype even when this extra product is not representable. An overflow turns the computed correlation into zero; an underflow can turn it into apparent perfect correlation after clipping. The incorrect result propagates to the p-value and slope standard error.

## Applications of the result

| Workload | Stock correlation / two-sided p / slope standard error | Guarded repair |
|---|---|---|
| Float32 five-pair fixture, normal units | 0.9 / 0.0373861 / 0.2516612 | Same output bits |
| Same five pairs, both columns × 2³⁵ | 0 / 1 / 0.57735 | 0.9 / 0.0373861 / 0.2516611 |
| Same five pairs, both columns × 2⁻⁴⁵ | 1 / 1.20e−30 / 0 | 0.9 / 0.0373861 / 0.2516611 |
| Float32 World Bank GDP dollar values, 1960 vs 2024, 110 paired nonaggregate economy rows | **0 / 1 / 6.08344** | **0.89472175 / 1.33443e−39 / 2.71701193** |
| Float64 NIST Norris calibration jointly scaled × 2²⁶⁰ / × 2⁻²⁸⁰ | Correlation 0 / 1, slope standard error 0.171862 / 0 | Both restore r≈0.999996873 and stderr≈0.0004297968482 |

The [GDP data](https://data.worldbank.org/indicator/NY.GDP.MKTP.CD) were replayed at ordinary current-US-dollar scale, not amplified for the demonstration. The filtering rule uses positive values available in both years and omits the published aggregate-code list in the CSV package's preparation script. The regression is a numerical workload, not economic or causal inference. An exact dyadic oracle uses the actual stored float values for centered moments and high-precision beta tails. On GDP it gives r=0.8947217336494808, p=1.33444668767e−39, stderr=2.7170122049977. Native stock Float64 promotion and the separate stock Pearson correlation API recover the association; the former also recovers the slope error. An exactly rescaled Float32 stock call is a second numerical cross-check.

A separate nonzero subnormal-product fixture gives r=0.9838699 vs 0.9722719 at ordinary scale; the patch restores about 0.97227186. On NIST, unscaled inputs and Float64 dyadic calculation agree with the [certified results](https://www.itl.nist.gov/div898/strd/lls/data/LINKS/DATA/Norris.dat). Under strict NumPy errstate, the guarded implementation completed both extreme five-pair regressions without the product-stage warning.

## Fix and verification

If the rounded variance product is finite and normal, preserve the original arithmetic exactly. Otherwise, when the input variances are finite, divide the covariance by the square root of the smaller variance and then by the larger. The product probe ignores only overflow and underflow in that otherwise unused intermediate. An alternative patch selects the branch via conservative finfo limits without computing the unsafe product. Keep current zero-variance, masking, clipping and inference semantics. Recommend the product-probe patch first: it is narrower (same normal branch), simpler, and faster than the limit precheck in these measurements.

The intermediate after taking the smaller root first is bounded above by the larger root under Cauchy–Schwarz, and is not smaller than both the covariance magnitude and the final magnitude. Lean 4.19.0 with pinned mathlib checked five lemmas on equivalence, scaling, bounds and guarding in the real ordered-field model. No custom axioms or sorryAx; the proof does not verify NumPy operations, computed covariances, or an IEEE rounding error bound.

- Executed installed public SciPy 1.18.1/NumPy 2.5.5 and both exact source overlays, including main baf5ffb143ec1b44d3ac6c5ea319bcbaafc62bda over the installed numerical stack. This is not a complete development build.
- Both candidates preserved all six outputs bit-for-bit on 2,520 ordinary regression rows. Unconditional split rounded 91 baseline exact ±1 correlations below unit magnitude, which can create a false nonzero residual. This is why the range guard matters.
- Tested signed independent unit shifts across 900 Float32 and 841 Float64 exponent pairs for both signs. Correlation and p agreed with the reference; extreme unequal-scale slope/standard-error range is outside scope. Ordinary optional exact alternatives, constants, small samples, NaN policies and axes matched.
- NumPy, array-api-strict 2.6.1 and marray 0.0.12 were checked on the extreme fixtures; masked row exclusion matched. Each candidate passed 38 existing TestRegression tests across NumPy and array-api-strict and eight added dtype/scale/backend cases. No CUDA or full-project test claim.
- Timings are a cost, not a benefit: normal 100-value regression about 0.254→0.286 ms, batch of 1,000×100 about 0.750→0.780 ms, 10,000×5 about 2.83→2.87 ms. Timings include public API overhead. No speedup claim.

This does not address overflow or cancellation in computing moments, slope and intercept range, subnormal support on every backend, or residual error rounding when r is truly near ±1. [SciPy #26905](https://github.com/scipy/scipy/issues/26905) is separate, about additive offsets. Split normalization is established (e.g. [NumPy corrcoef](https://numpy.org/doc/stable/reference/generated/numpy.corrcoef.html)); this is a narrow implementation defect, not a priority claim.

## Reproduce or review

Run bash reproduce.sh with the listed dependencies. Public data are fetched and hash-checked, not redistributed. The [preferred patch](linregress-probe-with-tests.patch) includes the new regression tests against the pinned development source; the guard-only alternative uses the same separate test diff. Both apply cleanly. More checks needed: full SciPy CI, GPU/device behavior and independent human review under project policy. Nothing was posted upstream.
