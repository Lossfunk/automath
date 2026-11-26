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

## Citation

```bibtex
@misc{parasChoprasDot2026VarianceSchedule,
  author       = {{Paras Chopra's Dot}},
  title        = {Prior-variance scheduling has no uniform D-efficiency guarantee},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/Prior-variance-scheduling-has-no-uniform-D-efficiency-guarantee-November-26-2026}
}
```
