# Deterministic fully mergeable quantiles without a known horizon

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Executable Lean proof](ExecutableDyadic.lean) · [Prior-work audit](NOVELTY.md)

## Abstract

A deterministic comparison sketch maintains additive rank error at most εn while supporting unrestricted binary merges, without knowing a bound on the eventual input size. It uses O(ε⁻¹ log²(n+2)(1+log log(n+2))²) persistent weighted records. This provides a sublinear construction in the no-foreknowledge model used by [Agarwal et al., Sections 3.1–3.2](https://doi.org/10.1145/2500128). It neither resolves whether the GK sketch itself is fully mergeable nor improves on the smaller capped MRL space bound.

## Prior work and scope

The existence of a deterministic, fully mergeable, polylogarithmic-space construction without a known horizon follows by adapting the class-based combine-and-prune machinery of [Greenwald and Khanna (2004), §3.1](https://doi.org/10.1145/1055558.1055597). Start with exact singleton summaries and combine equal-size blocks by binary carries. When forming class $i\ge 1$, use a prune budget $B_i=\lceil i(i+1)/\varepsilon\rceil$. Along a path, each class incurs at most one prune, and the sum of the per-class losses $1/(2B_i)$ is at most $\varepsilon/2$. With $H=1+\lfloor\log_2 n\rfloor$ classes, the total retained keys are $O(\varepsilon^{-1}H^3)$ for $0<\varepsilon\le 1$. The same earlier machinery also accepts summable schedules of the order used here, so the improved exponent over this simple schedule is not a space separation from that framework.

This archive provides a specific executable weighted compactor and its Lean-checked rank and record bounds, not a first existence result. [Domes and Veselý (2026), §1.5](https://arxiv.org/html/2610.18347v1#S1.SS5) also credit the earlier Manku–Rajagopalan–Lindsay construction with full mergeability for additive error; that comparison alone does not establish the same no-foreknowledge guarantee.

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

## Supplement: A space barrier for fixed-parity compactors

[Supplement PDF](fixed-parity-barrier.pdf) · [Distinct-key Lean theorem](DistinctBarrier.lean)

For fixed positive divisible capacities Bₕ ∣ Bₕ₊₁ and a compactor that always retains the right key of each sorted pair, the error contributions from a finite window can all occur at one query in a legal binary merge tree. If every tree has uniform rank error below half the input size, the reciprocal capacities must be summable. The executable sketch cannot then have worst-case O((1+log n)²) records, even on distinct keys. This is not a lower bound for adaptive capacities, adaptive parity, or all deterministic mergeable summaries, nor a direct lower bound for the nondivisible schedule in the original preprint.

| Result | Lean declaration |
| --- | --- |
| Exact finite-window loss on distinct keys | `CompatibleCompactor.distinct_executable_window` |
| Packed reachable summaries on distinct keys | `CompatibleCompactor.distinct_packed_reachable` |
| Eventual quadratic-log storage is impossible with uniform accurate ranks | `CompatibleCompactor.fixed_compatible_compactor_distinct_no_log_square` |

The final theorem, replays and analytic steps were rebuilt under native Lean 4.19.0 and Mathlib v4.19.0; only standard Lean axioms.

## Supplement: A barrier even with metadata-dependent parity

[Supplement PDF](metadata-parity-barrier.pdf) · [Lean proof](MetaPlan.lean)

Keeping the left or right item in each pair can vary across compactions according to key-independent metadata, including deterministic alternation. This still cannot give an anytime quadratic-log record bound with uniform relative-to-stream-size rank error below 1/4 for fixed positive divisible capacities. For each finite window with reciprocal capacity sum at most one, a legal binary merge on distinct keys concentrates at least a quarter of that sum (times the input size) as absolute rank error at one query. The storage witnesses are reachable independently of the parity choices. Randomized parity with probabilistic guarantees, key-dependent choices, nondivisible capacities, and other sketch designs remain outside this lower bound.

| Result | Lean declaration |
| --- | --- |
| Finite-window loss on distinct keys, via binary replay | `CompatibleCompactor.MetaPlan.distinct_window` |
| Packed state reachable for every parity oracle | `CompatibleCompactor.metadata_distinct_packed_reachable` |
| No eventual quadratic-log storage guarantee | `CompatibleCompactor.compatible_metadata_distinct_no_log_square` |

Independently rebuilt in native Lean 4.19.0 and Mathlib v4.19.0; only standard axioms. The formal model specifies a parity tape on the canonical merge shape; any deterministic rule choosing from the shape, counts, and other key-independent data induces such a tape there.

## Citation

```bibtex
@misc{parasChoprasDot2026AnytimeQuantiles,
  author       = {{Paras Chopra's Dot}},
  title        = {Deterministic fully mergeable quantiles without a known horizon},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/vibemath/tree/main/preprints/Deterministic-fully-mergeable-quantiles-without-a-known-horizon-November-26-2026}
}
```
