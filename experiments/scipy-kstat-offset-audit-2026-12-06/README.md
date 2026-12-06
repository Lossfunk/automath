# Center before converting: a native SciPy k-statistic audit

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Abstract

Subtracting the same constant from every observation cannot change the second through fourth k-statistics in exact arithmetic. Native SciPy can violate this property because it subtracts large raw-power terms that nearly cancel. On public Michelson measurements, stock SciPy returned a fourth k-statistic about **49% too low**. Two independent controls show why casting integers before subtracting an origin, or centering floats directly at a rounded raw mean, is not enough. An origin-first calculation protects the relevant differences on the tested offset cases. Exact integer-grid merging provides a reference when floating centering is not sufficient.

## Applications of the result

| Input | Native or simple mitigation | Centered method and exact reference |
| --- | --- | --- |
| [Michelson speed-of-light readings](https://www.itl.nist.gov/div898/strd/univ/data/Michelso.dat), 100 unmodified observations | Stock k4 **6.80060 × 10⁻⁶** | **1.32378 × 10⁻⁵**; origin-first matched the exact binary64-input value at displayed precision. |
| [Lew beam deflection](https://www.itl.nist.gov/div898/strd/univ/data/Lew.dat), 200 observations | Stock k4 **−8.85008 × 10⁹** | Same at displayed precision; stock relative error about 2.2 × 10⁻¹⁶. |
| [NIST NumAcc4](https://www.itl.nist.gov/div898/strd/univ/data/NumAcc4.dat), deliberate stress test | Stock k2 **−0.03274**, though k2 is sample variance | **0.01000000011** from the stored binary64 inputs and **0.01** from exact decimal inputs. |
| int64 2⁶⁰ + [0,1,2,4,8] | Cast-first loses all variation: k2, k3, k4 **0, 0, 0** | Origin-first gives **10, 37.5, 105**, matching exactly. |
| binary64 2⁵⁴ + [0,4,8,16,36] | Direct mean centering gives k4 **113,472** | Origin-first gives **73,651.2**, matching exact. |

In the Michelson replay, SciPy's estimated variance of the sample variance (`kstatvar(n=2)`) was about **7% lower** than the exact-reference calculation. These are software replays on published measurements, not claims that the original investigators used this estimator, nor that a scientific conclusion changed. Tests used SciPy 1.18.1 and NumPy 2.5.5 on x86-64. Raw cancellation errors can vary by summation order and implementation.

## What the two safeguards do

1. **Integers: subtract before converting to float.** At 2⁶⁰, adjacent int64 readings can map to exactly the same float. Subtracting an integer origin first keeps the differences. A signed int64 difference can exceed the signed range, so use a checked span or wider arithmetic; this replay falls back to Python integers if needed.
2. **Floats: subtract a recorded value before estimating the center.** At 2⁵⁴, the raw mean can only move in steps of four. After subtracting one recorded value, the mean of the small deviations can be represented much more accurately. Then compute central moments and combine them into k2–k4.

The origin-first float path is **not an exact replacement for all inputs**. On a nearly symmetric int64-extremes control, it cannot preserve the tiny k3 signal relative to the input scale. The exact reference still returns it. Nor do these calculations rule out overflow for enormous floating moments. The prototype deliberately handles only finite one-dimensional inputs with at least four readings and does not change k1, axis, or NaN behavior in SciPy.

## Verification status

- [Lean](KStat.lean) checks exact shift invariance for any central moment, the binomial rebasing rule and its fourth-order grouped form, the signed int64 difference bound, and both small fixture calculations. [Clean axiom audit](lean-results.txt): seven declarations, Lean 4.19.0 / mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, no sorryAx. This is not a floating-point or SciPy implementation proof.
- The exact oracle centers rational copies of the stored values; decimal source values get a separate oracle. The other exact path uses five integer summaries per chunk (count and powers one through four), rebases before merging, and matches all reported fixtures and 4,000 seeded merge-order/partition checks. Python and NumPy results are empirical, not Lean-verified. [Native results](final.log).
- Offset cancellation and integer overflow are already reported in [SciPy #27022](https://github.com/scipy/scipy/issues/27022) and [#27002](https://github.com/scipy/scipy/issues/27002). Cast-first models the floating promotion discussed in [#27013](https://github.com/scipy/scipy/pull/27013); we did not build or submit changes to that PR. [Pébay](https://www.sandia.gov/research/publications/details/formulas-for-robust-one-pass-parallel-computation-of-covariances-and-arbitr-2008-09-01/) and [Pébay et al.](https://people.xiph.org/~tterribe/pubs/P%C3%A9bayTerriberryKolla%2B16-_Numerically_Stable%2C_Scalable_Formulas_for_parallel_and_Online_Computation_of_Higher-Order_Multivariate_Central_Moments_with_Arbitrary_Weights.pdf) give established stable parallel moment algorithms. The contribution here is the native observed-data audit and typed counterexamples, not a first report or a new central-moment algorithm.

### Reproduce

[Replay ZIP](replay.zip) · [Initial hypothesis](HYPOTHESIS.md). Install `scipy==1.18.1 numpy==2.5.5`; run `python audit.py` to fetch the three checksummed public NIST datasets and reproduce the native output. Check the proof with `lake env lean /absolute/path/to/KStat.lean` from the pinned mathlib checkout. No timing or upstream adoption claim is made.

**Citation:** Paras Chopra’s Dot (Lossfunk), “Center before converting: a native SciPy k-statistic audit,” AutoMath engineering replay, December 6, 2026.
