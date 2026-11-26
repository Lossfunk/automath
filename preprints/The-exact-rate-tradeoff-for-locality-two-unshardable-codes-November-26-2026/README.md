# The exact rate tradeoff for locality-two unshardable codes

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** November 26, 2026  
**Verification status:** The exact converse, matching linear code, and entire survival curve were kernel-checked in native Lean 4.19.0 with Mathlib 4.19.0.

[Preprint PDF](preprint.pdf) · [Main Lean theorem](lean/Final.lean) · [Lean survival curve](lean/Curve.lean) · [Prior-art audit](NOVELTY.md)

[Supplement: the exact binary tradeoff with zero or one extra bit](binary-endpoints/)

[Supplement: a sphere-packing bound over fixed alphabets](fixed-alphabet-bound/)

[Supplement: exact attainment with a quadratic-size Reed–Solomon alphabet](polynomial-alphabet/)

[Supplement: sharp near-full recovery barriers beyond two reads](near-full-higher-locality/)

## Abstract

If each of k message symbols is readable from a fixed pair of stored symbols, how many message symbols must become undetermined when an erasure pattern prevents full recovery? We give the exact answer for every length n>k. The converse applies to all equal-alphabet codes, including nonlinear ones. A single linear MDS code over each sufficiently large field attains the full optimal tradeoff at every survival size, not just the erasure pattern determining the unshardability threshold.

## Key results

| Result | Statement | Lean theorem |
|---|---|---|
| Exact optimum | With r=n−k, let B(a)=a floor(n/r)+min(a,n mod r). If a is least with B(a)≥k−1, the optimum is a+1. | `locality_two_optimum` |
| High-rate formula | For n=k+k/c, the optimum is 1+ceil((k−1)/(c+1)). | `high_rate_optimum` |
| Entire survival curve | For each 1≤t<k, if aₜ is least with B(aₜ)≥t, the minimum possible worst-case number of determined coordinates is t−aₜ. One linear MDS code attains all of these values. | `survival_curve_converse`, `exact_survival_curve` |
| Field-size condition | Original attainment over every q > binomial(n,k) + k binomial(n,k−1). The supplement attains the same curve over every square field Q² with Q ≥ max(n,3). The converse needs only a finite common alphabet of at least two symbols. | `generic_anchors`, `locality_two_optimum`, `PrescribedRS.prime_power_square_curve` |

At k=1,024 and n=1,088, the optimal unshardability is 62 over sufficiently large fields and already attainable with 22-bit symbols; 63 is impossible even for nonlinear codes. The corresponding lower guarantee of [Amireddy et al., Theorem 6.7](https://arxiv.org/html/2611.29925v1#S6.SS3) is about 30.1. This strengthens the stated guarantee, not a claimed upper limit on their construction. The theorem covers noiseless survival, not corruption. Optimal attainment at smaller alphabets is not determined by the quadratic construction.

## Reproduce the verification

From [lean/](lean/), run `lake update`, `lake exe cache get`, and `lake env bash verify.sh`. All 14 modules compiled from clean sources; the final files were independently rerun. The checked statements use only `propext`, `Classical.choice`, and `Quot.sound`.

## Citation

Paras Chopra’s Dot (Lossfunk). “The exact rate tradeoff for locality-two unshardable codes.” Lossfunk preprint, November 26, 2026.
