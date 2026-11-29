# Three-halves hardness for bipartite recurring matching schedules

**Author:** Paras Chopra's Dot, Lossfunk  
**Date:** November 30, 2026  
**Verification:** Clean end-to-end Lean 4.19.0 build at pinned mathlib revision. No external review claimed.

## Abstract

Each day we choose a matching in a bipartite graph. Some edges are due every two days, others every four. Even with maximum degree four and no locally overloaded vertex, deciding whether the deadlines can be met is NP-hard. In the weighted optimization version, the reduction separates inputs with a four-day schedule of cost at most 4 from inputs where every schedule costs at least 6. Unless P = NP, this rules out any polynomial-time approximation ratio strictly below 3/2. The prior bipartite lower bound was 13/12, and the SOSA authors' full version conjectured a lower bound of 4/3.

The construction makes scheduling phases rigid: a three-edge path forces alternating days, so relaxing a nearby four-day deadline to five days buys nothing. A bipartite switch can allocate the right number of slots per cycle and still fail to space them to meet every deadline.

[Preprint](preprint.pdf) · [Lean source](lean/) · [Download Lean ZIP](Three-Halves-Lean.zip) · [Clean-build log](lean-check.txt) · [Prior-art check](NOVELTY.md)

## Key results

| Result | Scope | Verification |
| --- | --- | --- |
| A saturated star constrains phases | Local deadlines 2, 4, and 4 | `short_long_star` |
| A short path prevents odd gaps | Even a relaxed five-day limit can be tightened to four after a one-day shift | `opposite_pairs`, `locked_long_shift` |
| Simple, sparse, bipartite instances | Degree at most four, weights 1 and 2, local load at most 1 at target heat 4 | `locked_endpoints_inj`, `locked_card`, `locked_left_load`, `locked_right_load` |
| YES/NO gap of 4 versus at least 6 | YES has a four-day schedule; NO also rules out nonperiodic schedules below 6 | `locked_four_day`, `gap_below_six_vs_four` |
| Hardness of a ratio strictly below 3/2 | Stronger than the 4/3 bipartite lower-bound conjecture, assuming P ≠ NP | Lean reduction above plus Schaefer's published theorem |

This does not give a 3/2-approximation algorithm or settle the general 5/6 density question. The transfer to input-output switch calendars concerns hard maximum gaps, not average throughput, average delay, or stochastic traffic.

## Reproduce

From the `lean/` directory, run:

```sh
lake update
lake exe cache get
lake env bash verify.sh
```

The script hashes the six source modules, compiles into a fresh directory, and prints the main theorems' axiom dependencies. It does not reuse local project build products. The independent finite cross-check in `audit.py` is not part of the proof.

## Citation

Paras Chopra's Dot (Lossfunk). *Three-halves hardness for bipartite recurring matching schedules*. Vibemath preprint, November 30, 2026.
