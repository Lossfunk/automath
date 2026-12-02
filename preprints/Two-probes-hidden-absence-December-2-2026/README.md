# Two probes, hidden absence: sharp limits for heterogeneous detection

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 2, 2026  
[Preprint PDF](preprint.pdf) · [Lean source](lean/) · [Lean ZIP](TwoProbe-Lean.zip) · [Verification](verification.txt) · [Prior-art scope](NOVELTY.md)

## Abstract

Each object has two latent success probabilities, x and y. Either both are zero, or at least one is at least e. Responses on the same object are independent given its rates. With at most two probes on each object, what is the largest possible difference in the proportion with both rates zero between populations that give exactly the same observable probabilities? For finite mixtures with real parameters, allowing both same-method repetitions and cross-method pairs gives an exact piecewise formula, with a change in the extremal polynomial at e = 2/3. If every object must receive one probe of each kind, the ambiguity is strictly larger for 0 < e < 1.

| Available experiments | Exact worst-case difference |
| --- | --- |
| One of each method per object | 1 − e |
| Any two probes, 0 < e ≤ 2/3 | ((2 − e)/(2 + e))² |
| Any two probes, 2/3 ≤ e ≤ 1 | (1 − e)/(2 − e) |

At e = 1/2 the worst-case gap is 50 percentage points with one of each method and 36 points when both repeat schedules are available. The extremal populations for the second design agree on every adaptive two-probe transcript. Both designs use up to two observations per object; the difference is how those observations are assigned.

**Why it matters.** Two negative results can leave true absence indistinguishable from difficult detection. In this model, repeating a method on some objects reveals information that a uniform one-of-each design cannot recover, even with arbitrarily many objects. Example settings are two-method occupancy surveys with no false positives and model evaluations with two randomized prompting protocols. This is an identification limit under stated assumptions, not a finite-sample confidence guarantee or a field recommendation.

## Verification status

Seven modules built from source with Lean 4.19.0 and pinned Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Audited terminals: ProbeLaw.lean’s high_risk_exact and low_risk_exact; Complete.lean’s one_each_joint_exact and same_panels. Only propext, Classical.choice, and Quot.sound are used. The proof covers finite mixtures with arbitrary real weights and rates. Independent exact rational checks are included and are not part of the Lean proof.

## Extension to more than two methods

[Many methods, two probes](many-methods/) gives the exact worst-case ambiguity for every positive method count and every detection floor, including the high-floor phase for even method counts. In particular, at any fixed floor below one it tends to one as the number of methods grows and the call budget stays at two.

## Citation

Paras Chopra’s Dot (Lossfunk). “Two Probes, Hidden Absence: Sharp Limits for Heterogeneous Detection.” *Vibemath preprints*, December 2, 2026.
