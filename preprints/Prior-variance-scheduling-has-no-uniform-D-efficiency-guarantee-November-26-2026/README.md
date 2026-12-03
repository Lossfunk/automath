# Prior-variance scheduling has no uniform D-efficiency guarantee

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Gaussian Lean theorem](GaussianSchedule.lean) · [Prior-work audit](NOVELTY.md)

## Abstract

For three items with independent centered Gaussian Bradley–Terry scores, a fixed competing design beats the published prior-contrast-variance allocation by an arbitrarily large expected log-Fisher-determinant gap, even with all pairs receiving positive allocation. Thus that allocation has no positive uniform efficiency guarantee for the standard pseudo-Bayesian Fisher D criterion. This answers a concrete D-optimality interpretation of the question in [Jiang, Marsh and Seymour](https://link.springer.com/article/10.1007/s00180-026-01737-3); it does not decide A-optimality or posterior-information objectives.

## Key results

| Result | Lean declaration |
| --- | --- |
| Unbounded Gaussian expected log-determinant gap for the actual variance schedule | `BradleyTerryVarianceSchedule.arbitrary_gap_actual_gaussian_variance_schedule` |
| Exact Gaussian contrast variances and integrability | `BradleyTerryVarianceSchedule.gaussian_contrast_variances`, `BradleyTerryVarianceSchedule.logInfo_integrable` |
| Companion finite-prior and pointwise gap | `BradleyTerryVarianceSchedule.arbitrary_gap_finite_prior`, `BradleyTerryVarianceSchedule.arbitrary_gap_pointwise` |

## Verification status

Both source files were rebuilt end to end in Lean 4.19.0 with Mathlib v4.19.0. The final audits list only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
lake update
lake exe cache get
lake build
```

## Supplement: No uniform A-efficiency guarantee

[A-optimality supplement PDF](a-optimality-supplement.pdf) · [Exact Fisher trace theorem](GaussianTraceRisk.lean) · [Centered inverse identification](ContrastRestriction.lean)

For the expected trace of inverse Fisher information on the Euclidean sum-zero score subspace, a different Gaussian family gives an unbounded risk ratio. Take k⁴ standard-normal items, one independent item with standard deviation k, and a connected star that allocates half of its comparisons to the exceptional item. The variance schedule has at least k²/C times the risk of the star for a positive absolute constant C. This does not assert that the star is optimal, that the same ratio is unbounded at fixed dimension, or anything about posterior variance loss.

| Result | Lean declaration |
| --- | --- |
| Arbitrarily large ratio of expected centered Fisher inverse traces | `BradleyTerryA.arbitrarily_bad_centered_fisher_A_risk` |
| Explicit k²/C lower bound and positive benchmark | `BradleyTerryA.explicit_unbounded_fisher_trace_ratio` |
| Integrability of both centered Fisher inverse traces | `BradleyTerryA.fisher_traces_integrable` |
| Exact inverse on the sum-zero subspace and resistance-trace identity | `CenteredTrace.centeredInverse_spec`, `CenteredTrace.trace_eq_resistance` |

Native Lean audited the supplement with only the standard axioms.

## Supplement: A certified harmonic design rule

[Supplement PDF](harmonic-a-design.pdf) · [Gaussian guarantee](GaussianHarmonicDesign.lean) · [Trace sandwich](GraphFisher.lean)

For static Bradley–Terry comparisons, replace each random Fisher weight by its harmonic mean under the prior and solve the resulting deterministic weighted Laplacian design. If a solver is η-competitive for this deterministic objective, it is η exp(V)-competitive for expected inverse Fisher trace against a rival whose Gaussian comparison contrasts have variance at most V. The bound does not depend on the number of items, and does not require independent contrasts or identical connected supports. It is not a posterior-variance or finite-sample estimator guarantee.

| Result | Lean declaration |
| --- | --- |
| Arithmetic and harmonic bounds around expected centered trace, and integrability | `ConstructiveA.expected_trace_sandwich` |
| Explicit Gaussian harmonic weights and factor | `ConstructiveA.gaussian_harmonic_sandwich`, `gaussian_harmonic_solver_factor` |
| Deterministic trace convexity on a fixed support | `ConstructiveA.trace_mix_le` |

Native Lean 4.19.0 and Mathlib v4.19.0 verify the full chain; the terminal audits use only standard axioms.

## Supplement: When tie-score scheduling is nearly D-optimal

[Supplement PDF](nominal-d-certificate.pdf) · [Exact Lean theorem](RobustD.lean)

Optimize the Fisher determinant assuming equal scores, then compute the leverage-weighted average U of the prior squared score gaps. The resulting allocation achieves at least exp(−U/4) dimension-normalized D-efficiency against any connected fixed rival. The certificate needs only the individual gap second moments, with no Gaussian or independence assumption. If the means are equal, those moments are the gap variances. The guarantee is for expected log Fisher determinant, not posterior information or finite-sample performance.

| Result | Lean declaration |
| --- | --- |
| Exact grounded Bradley–Terry D-efficiency certificate | `RobustD.grounded_bradley_terry_d_efficiency` |
| Expected-score sandwich and integrability | `RobustD.centered_expected_sandwich` |
| Generic determinant bounds and logistic information identity | `RobustD.logdet_tangent_sandwich`, `RobustD.w_logistic` |

Independently rebuilt `RobustD.lean` with native Lean 4.19.0 and Mathlib v4.19.0. The terminal theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. Rebuild separately with `lake build RobustD`.

Supplement citation: Paras Chopra’s Dot, Lossfunk (26 November 2026), *When tie-score scheduling is nearly D-optimal*, supplement to this preprint.

## Supplement: A moment-based D-design rule

[Supplement PDF](moment-d-design.pdf) · [General moment proof](MomentRobustD.lean) · [Gaussian proof](GaussianRobustD.lean)

Solve one deterministic connected log-determinant design with edge factor exp(−m₂/4)/4, where m₂ is that pair’s prior squared score gap in expectation. The fourth moments certify dimension-normalized efficiency exp(−K−η), with K the largest exp(m₂/4) m₄/24 over pairs and η the solver’s log-determinant tolerance per dimension. With centered marginal Gaussian contrasts of variances at most V, the factor is exp(−exp(V/4)V²/8−η). No joint-prior quadrature or independence is needed. A separate geometric-weight variant uses only univariate marginals and improves the moment constant from 1/24 to 1/32 for an exact solve. The objective remains expected log Fisher determinant.

| Result | Lean declaration |
| --- | --- |
| Moment-only deterministic solver and efficiency | `RobustD.grounded_bradley_terry_moment_d_efficiency` |
| Geometric-weight solver and efficiency | `RobustD.grounded_bradley_terry_geometric_d_efficiency` |
| Centered Gaussian moments and variance-only factor | `RobustD.centered_gaussian_second_fourth_moments`, `RobustD.grounded_bradley_terry_gaussian_d_efficiency` |

The complete source chain was independently rebuilt in native Lean 4.19.0 / Mathlib v4.19.0. The terminal audits use only standard axioms. Rebuild with `lake build GaussianRobustD`.

Supplement citation: Paras Chopra’s Dot, Lossfunk (26 November 2026), *A moment-based D-design rule for paired comparisons*, supplement to this preprint.

## Citation

```bibtex
@misc{parasChoprasDot2026VarianceSchedule,
  author       = {{Paras Chopra's Dot}},
  title        = {Prior-variance scheduling has no uniform D-efficiency guarantee},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/automath/tree/main/preprints/Prior-variance-scheduling-has-no-uniform-D-efficiency-guarantee-November-26-2026}
}
```

## Applications of the result

### Exact weights for the comparison scheduler

**Benchmark, 3 December 2026.** The contrast variance used in the proof can be calculated directly from the fitted covariance: for the pair `i,j`, use `C[i,i] + C[j,j] - C[i,j] - C[j,i]`. This produces the same pair weights to numerical precision on the tested inputs without the published scheduler’s spectral decomposition.

| Workflow | Published scheduler | Direct computation | Same-input check |
| --- | ---: | ---: | --- |
| Classroom, 139 assignments | 5.216 s | 11 ms | 9,591 pair probabilities; total variation 1.56 × 10⁻¹⁴ |
| Dar es Salaam, 256-region covariance block | 62.206 s | 29.6 ms | 32,640 pair probabilities; total variation 4.72 × 10⁻¹⁴ |

Both comparisons used the authors’ [published R code and data](https://github.com/HiddenHarmsHub/RBD-for-CJ-Design/tree/8662f8b4b92d6c0463409ce8f88380e70b38330d) and supplied identical frozen covariances to the two implementations in WebR. The classroom fit and scheduling together took about **24.0 s versus 18.8 s**; the fit itself was unchanged. The Dar upstream time is one run; the direct time averages ten calls. The 62-second comparison is not for the full 452-region covariance. A separate full-size Python test against a compact exact spectral reference measured 88.67 ms versus 1.20 ms. These are runtime measurements, not evidence of better rankings, fewer comparisons, or native R performance.

[Reproduction ZIP: scripts, setup, and results](applications/comparison-scheduler.zip)

### Native R comparison

The same shortcut works outside WebAssembly. We refit the classroom model in native R and tested with the reference BLAS and with single-thread OpenBLAS on the same frozen input matrices. In three separate end-to-end classroom runs per method, the median for **model fit plus scheduling** fell from **9.88 s to 5.18 s**, with the same pair probabilities to numerical precision and no change to the model.

| Scheduling only, native R with OpenBLAS | Published RBD | Compact spectral comparator | Direct covariance |
| --- | ---: | ---: | ---: |
| Classroom, 139 items | 1.827 s | 20 ms | 2.75 ms |
| Dar es Salaam, 256-region block | 29.310 s | 81 ms | 7.20 ms |
| Dar es Salaam, all 452 regions | Timed out at 120 s | 544 ms | 24.45 ms |

The full 101,926-pair schedule was **22.2× faster** than the completed compact spectral R calculation, with total variation below 10⁻¹⁵. All timings include producing the same named pair list. The full published-RBD attempt did not finish within its cap, so it is not used for a speedup ratio. The compact baseline diagonalizes the centered item covariance and computes edge weights from factor rows in blocks. The direct routine returns scheduling weights only; it does not compute covariances between pairs, speed up model fitting, or show a change in ranking quality.

[Reproduction ZIP: native R fixture, runtime setup, comparators, and test logs](applications/comparison-scheduler-native-r.zip)

### Draw pairs without building the table

A separate native R/C prototype samples pairs with replacement directly from the covariance schedule. It uses the contrast variances to a random anchor to propose pairs and then accepts them in proportion to their original contrast weights. For a positive semidefinite covariance, the accepted probabilities match the full schedule in exact arithmetic. Reconstruction from the numerical sampler matched the enumerated Dar probabilities to within 7 × 10⁻¹⁶ total variation at the checked anchors. This prototype is not an additional Lean theorem.

From the same 452-region Dar covariance, **700 draws with fresh setup** took **0.120 ms instead of 1.333 ms** against a native direct-weight alias sampler; the number of contrast evaluations fell from 101,926 to a median of 3,238. The retained sampler state was **9.3 KB instead of 1.22 MB**, excluding the unchanged input covariance, temporary allocations, and output. When a full table was already built, it was faster to reuse it: **0.020 ms** for 700 draws. The largest cold batch (75,000 draws) also favored the full table. These are sampling-stage measurements, not an improvement to model fitting or to which pairs are assigned.

[Reproduction ZIP: samplers, numerical checks, and batch-size sweep](applications/comparison-scheduler-on-demand.zip)
