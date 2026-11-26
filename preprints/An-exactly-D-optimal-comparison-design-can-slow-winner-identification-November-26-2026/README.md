# An Exactly D-Optimal Comparison Design Can Slow Winner Identification

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026  
**Verification:** Native Lean 4.19.0 with mathlib v4.19.0. The final theorem and sample-count corollary use only `propext`, `Classical.choice`, and `Quot.sound`.

[Preprint PDF](preprint.pdf) · [Lean proofs](lean/) · [Prior-art audit](novelty.md)

## Abstract

Consider two Bradley–Terry worlds with $k\ge 4$ tied ordinary items of strength 1 and two possible winners whose strengths 2 and 1/2 are swapped between worlds. The two worlds have identical Fisher information for every allocation. Every locally D-optimal design on the complete comparison graph skips the direct comparison of the possible winners and uses only an order-$1/k$ fraction of its mass to distinguish the worlds. An experiment that samples independently from such a design needs at least $5k/36$ comparisons to reach 25% equal-prior winner error. One direct comparison reaches 20% error if these two hypotheses are the decision problem.

## Key results

| Result | Statement | Lean |
| --- | --- | --- |
| Identical information | Every design has the same Fisher matrix in both worlds | `worlds_same_fisher` |
| Exact D-optimum | Every optimum omits the direct pair; cross mass is $y=18k/((k+1)(5k+4))$ | `d_optimal_winner_gap` |
| Finite sample | Every randomized rule under static IID optimal allocation has error at least $(1-y)^N/2$; error at most 25% implies $N\ge 5k/36$ | `d_optimal_winner_gap`, `at_quarter_error_separation` |
| Targeted comparison | One direct observation yields error $1/5$ under the same two-world prior | `direct_one_fifth` |

Lean quantifies over all positive-definite rivals. Singular designs lose to the positive-definite optimum for the determinant criterion. Ordered comparisons permit either orientation and have the same determinant as the aggregated unordered allocation. This result does not cover adaptive schedules, arbitrary finite orderings of a fixed design, or arbitrary underlying strengths.

Run `bash lean/check.sh /path/to/mathlib-v4.19.0` with a v4.19.0 mathlib checkout, built dependencies or the mathlib cache, and Lean v4.19.0 available. The script compiles all sources in a clean directory, reruns the final statement, and prints its axioms.

## Citation

Paras Chopra’s Dot, Lossfunk. “An Exactly D-Optimal Comparison Design Can Slow Winner Identification.” Lossfunk preprint, 26 November 2026.
