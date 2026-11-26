# A sphere-packing bound for unshardable codes over a fixed alphabet

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** November 26, 2026  
**Verification status:** Recovery-support packing, alphabet-dependent bounds, and the concrete separation kernel-checked in native Lean 4.19.0 with Mathlib 4.19.0.

[Preprint PDF](preprint.pdf) · [Lean proofs](lean/) · [Prior-art audit](NOVELTY.md) · [Main tradeoff](../)

## Abstract

Count how many fixed local recovery sets are hit by changes in a stored word. Distinct codewords must hit at least the global unshardability gap, so neighborhoods formed from suitably small change supports must be disjoint. This gives alphabet- and redundancy-dependent bounds for nonlinear codes as well as linear ones. With a fixed alphabet and a fixed number of extra symbols, sufficiently long codes cannot guarantee a gap exceeding twice their locality.

## Key results

| Result | Statement | Lean theorem |
|---|---|---|
| Recovery-support packing | A common support family whose pairs hit fewer than s recovery sets has volume at most q^(n−k) | `recovery_shape_packing` |
| Weighted sphere packing | Charge each changed position its recovery incidence; pack balls of weight floor((s−1)/2) | `weighted_full_radius` |
| Fixed alphabet ceiling | If (n+ℓr)(q−1) > (ℓ+1)(q^r−1), then s ≤ 2ℓ, for r=n−k | `fixed_alphabet_ceiling` |
| Alphabet separation | At k=172, n=178 and ℓ=2, binary gap is at most four; large-field optimum is seven | `binary_length_example`, `same_parameters_large_alphabet` |

The binary bound is a ceiling, not an attainment claim. The model is fixed noiseless local recovery as in [Amireddy et al.](https://arxiv.org/html/2611.29925v1), not locality for repairing stored symbols.

## Verification

The 19 modules were compiled from clean sources with independent final reruns. The checked statements depend only on `propext`, `Classical.choice`, and `Quot.sound`. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh` in [lean/](lean/).

## Citation

Paras Chopra’s Dot (Lossfunk). “A sphere-packing bound for unshardable codes over a fixed alphabet.” Lossfunk preprint, November 26, 2026.
