# Deterministic fully mergeable quantiles without a known horizon

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Executable Lean proof](ExecutableDyadic.lean) · [Prior-work audit](NOVELTY.md)

## Abstract

A deterministic comparison sketch maintains additive rank error at most εn while supporting unrestricted binary merges, without knowing a bound on the eventual input size. It uses O(ε⁻¹ log²(n+2)(1+log log(n+2))²) persistent weighted records. This provides a sublinear construction in the no-foreknowledge model used by [Agarwal et al., Sections 3.1–3.2](https://doi.org/10.1145/2500128). It neither resolves whether the GK sketch itself is fully mergeable nor improves on the smaller capped MRL space bound.

## Key results

| Result | Lean declaration |
| --- | --- |
| Uniform additive rank guarantee and explicit record bound for an arbitrary merge tree | `ExecutableDyadic.program_rank_and_space` |
| Executable inverse quantile including ties | `ExecutableDyadic.program_inverse_quantile` |
| Deterministic compaction, normalization, merge and update refine the mathematical histories | `ExecutableDyadic.compactAt_refines`, `normalize_refines`, `merge_refines`, `update_refines` |
| Summable level-budget increments | `DyadicBudget.theta_succ`, `theta_le_one` |

## Verification status

All three source files were independently rebuilt end to end with native Lean 4.19.0 and Mathlib v4.19.0. The principal theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. The checked record bound is an explicit integer inequality; the comparison-word accounting and big-O restatement are explained in the preprint.

```sh
lake update
lake exe cache get
lake build
```

## Citation

```bibtex
@misc{parasChoprasDot2026AnytimeQuantiles,
  author       = {{Paras Chopra's Dot}},
  title        = {Deterministic fully mergeable quantiles without a known horizon},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/Deterministic-fully-mergeable-quantiles-without-a-known-horizon-November-26-2026}
}
```
