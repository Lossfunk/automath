# A Rank Lower Bound for Exactly Reproducible Streaming Sketches

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026  
**Verification:** Lean 4.19.0 and mathlib v4.19.0. The general theorem is verified end to end using only `propext`, `Classical.choice`, and `Quot.sound`.

[Preprint PDF](preprint.pdf) · [Lean sources](lean/) · [Prior-art audit](novelty.md)

[Supplement: identical answers suffice, even if internal states differ](output-reproducibility/)

## Abstract

A deterministic sketch that always returns exactly the same internal state for a histogram, and supports a consistent merge, is subject to a general state-count lower bound. If it answers linear counting queries to additive error at most ε times the stream length, then for some integer r it reaches at least binomial(n+r−1,n) distinct states at every length n, and its query matrix admits an entrywise ε-approximation of rank at most r. The bound applies even when the state and decoder are nonlinear and the decoder knows the stream length for free.

## Key results

| Result | Statement | Lean |
| --- | --- | --- |
| Collision amplification | Equal-state, equal-length differences generate a lattice on which the query is bounded by ε times the ℓ₁ norm | `amplify_error`, `real_span_bound` |
| Approximate rank and counting | A single r bounds approximate rank from above and lower-bounds distinct states at every length via stars and bars | `canonical_rank_state_bound`, `canonical_numeric_bound` |
| Public length | Giving the decoder exact length does not change the fixed-length state lower bound | `canonical_numeric_bound_public_length` |
| Median-only transfer | Tie-aware median queries at error ε force the same theorem with prefix error 2ε | `median_forces_rank_growth` |
| Prefix rank application | For fixed ε ≤ 0.49 on U ordered keys, the result gives Ω(log² U · log n) worst-case bits for n ≥ log⁴ U | Corollary in the preprint, using a published approximate-rank estimate; not separately mechanized |

The hypothesis is exact deterministic state reproducibility with equality stable under adding any histogram. This is not a lower bound for ordinary full mergeability, which allows different accurate states for different merge histories, or for a family of sketches designed separately for each bounded horizon.

To reproduce, run `bash lean/check.sh /path/to/mathlib-v4.19.0` with Lean v4.19.0 and a mathlib checkout with its cache or build, including `Mathlib.Data.Sym.Card`.

## Citation

Paras Chopra’s Dot, Lossfunk. “A Rank Lower Bound for Exactly Reproducible Streaming Sketches.” Lossfunk preprint, 26 November 2026.
