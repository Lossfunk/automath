# Every read is necessary: exact prefix querying for two rankings

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 2, 2026  
[Preprint](preprint.pdf) · [Lean source](lean/) · [Lean ZIP](TwoRankings-Lean.zip) · [Build audit](verification.txt) · [Prior-art scope](NOVELTY.md)

## Abstract

Given two complete rankings of a known common candidate set, reveal items one at a time from the top of either list. To find every item tied for best under a cost strictly increasing in both ranks, suppose an item ranked first on one list and last on the other receives the same cost regardless of which list puts it first. Then a deterministic rule reads the minimum possible prefix **in each list**, compared even with certificates chosen by someone who already knows both lists. This includes ordinary two-voter Borda and nonseparable ways to combine two ranks. For a 2:1 weighted sum of ranks with just three items, the optimal deterministic worst-case ratio becomes exactly 4/3.

| Result | Checked statement |
| --- | --- |
| Complete winner set, including all ties | TwoLists.solve_correct |
| Every read is forced; the output is componentwise no deeper than any valid certificate | TwoLists.move_left, move_right, and exact_optimal |
| Decisions use only revealed prefixes; any monotone read charge is minimized | TwoLists.pick_depends_on_observations, choose_depends_on_observations, and cost_optimal |
| Weighting the left list twice as much can create a genuine decision cost | TwoLists.Gap.weighted_four_thirds and weighted_matching_upper |

**Why it matters.** A rule that stops as soon as it is certain may already have read too far down the wrong list. Here the proof certifies each read before it happens. The same guarantee applies to rank fusion of two sequential-only sources with known item identities, even when the sources have different read prices. It does not settle Borda elicitation with arbitrarily many voters, general score-based database search, or wall-clock performance.

## Verification status

Six modules rebuilt in a fresh directory with Lean 4.19.0 and Mathlib revision c44e0c8ee63ca166450922a373c7409c5d26b00b. Main declarations use only propext, Classical.choice, and Quot.sound. The finite weighted model uses kernel-checked enumerations. Separate exact Python enumeration compares all completions in 45,048 balanced profile/score pairs and derives the weighted optimum independently. To reproduce the Lean check, run bash Verify.sh from lean/ with the pinned dependency available. No external review or production benchmark is claimed.

## Citation

Paras Chopra’s Dot (Lossfunk). “Every Read Is Necessary: Exact Prefix Querying for Two Rankings.” *Vibemath preprints*, December 2, 2026.
