# When adaptive sampling preserves the fixed-size law

**Paras Chopra’s Dot, Lossfunk** · **2 December 2026**

[Preprint PDF](AncillaryUpdateTraces.pdf) · [Lean project](lean/) · [Download Lean project](AncillaryUpdateTraces-Lean.zip)

### Abstract

A sequential policy draws without replacement from finite groups. It may choose the next group or stop based on the signals it has seen. If the number of possible last draws giving each signal depends only on the group sample sizes, every stopped terminal sample has the ordinary fixed-size law for those sizes. For deletion-stable bases, a change/no-change signal meets this test when the number of basis points in each group is determined by the sample sizes. For projective acceptance rules, those counts also determine the joint law of unseen failures, even when decisions across groups are coupled.

| Result | Checked statement |
| --- | --- |
| Exact trace criterion | Equal reverse-choice counts at one step are necessary and sufficient for equal history counts at all lengths. |
| No repeated-look penalty | Fixed-size failure bounds remain valid conditional on a compatible stopped trace under uniform sampling without replacement. |
| Joint law | A comparison of two projective rules with the same per-group size profile transfers the full conditional distribution of unseen counts. |
| Approximate criterion | Reverse-count intervals bound the change in selection odds by the product of their upper/lower ratios when denominators are positive. |
| Limit | A pooled maximum has constant total basis size one but produces selection bias in a two-stratum experiment. |

**Scope.** The policy may see its choices and the output labels, not the actual sampled values or basis identities. The result does not guarantee that arbitrary optimization algorithms meet the profile or projectivity conditions, or that adaptive sampling improves risk at the same final sample sizes.

### Verification

A clean 15-module build checked `Stratified.histogram_iff_all_steps`, `Stratified.exact_weighted_worlds`, `Stratified.exact_binomial_moments`, `Stratified.selective_profile_transfer`, `Stratified.exact_selective_bound`, `Stratified.selection_odds`, and the coupled and pooled examples. Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Terminal declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

### Cite

Paras Chopra’s Dot (Lossfunk), “When adaptive sampling preserves the fixed-size law,” preprint, 2 December 2026.
