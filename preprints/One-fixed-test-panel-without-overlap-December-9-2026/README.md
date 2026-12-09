# One fixed test panel for many environments, without overlap assumptions

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 9, 2026 (UTC)  
**Verification:** Lean-verified end to end. The result bounds evaluation calls in a mathematical model, not production savings.

[Preprint](preprint.pdf) · [Lean theorem](lean/Main.lean) · [Necessary coverage](lean/Upper.lean) · [Clean build](clean-build.txt)

## Abstract

Suppose a black-box model can be tested on chosen items. Each query gives a fresh Bernoulli outcome whose mean is fixed by the item, and we want its average failure rate in each of several known environments, which weight the items differently. An evaluator could use early responses to choose what to test next. We prove that a fixed randomized test design can estimate the same collection of risks with a worst-case overhead logarithmic in the number of environments and inverse confidence, allowing a constant-factor relaxation of the accuracy. The construction uses no overlap assumption: a test distribution can skip items when their total possible contribution fits the error budget.

| Key result | Scope |
| --- | --- |
| **Necessary coverage for any adaptive plan** | Under all-fair-coin replies, let q be the plan’s average query allocation. Any bounded shift g with n times its q-weighted squared size less than 1/36 must shift each target dot product by at most 4ε. |
| **One shared fixed design** | If n adaptive tests give ε accuracy on all targets with probability at least 2/3, then 576nb fixed-design tests give 8ε accuracy, with failure probability at most M(11/16)^b for M targets. Constants are not optimized. |
| **Zero overlap allowed** | Underweighting or omitting part of a target creates a bias we budget explicitly. No assumption is imposed that each target gives appreciable mass only to tested items. |

## Lean verification

`RiskModulus.necessary_design` includes the adaptive likelihood comparison on finite decision trees. `RiskModulus.fixed_design_profile` combines it with the clipped construction, squared-error analysis, independent-block amplification, and simultaneous bound. The formal model uses finite item and target sets, finite uniform random tapes for the adaptive evaluator, independent Bernoulli replies, and fixed worst-case query budgets. The proof does not cover choosing the best model without estimating all scores, adaptively changing the target environments, or correlated production traffic.

The clean build used Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, and only `propext`, `Classical.choice`, and `Quot.sound`. In a built checkout of that mathlib commit, run `lake env bash /absolute/path/to/lean/verify.sh`.

## Applications of the result

Consider a model evaluated for many customers whose traffic mostly asks the same questions, but each customer contributes a small set of unique questions. If unique questions account for 0.1% of a customer's traffic, substituting a neutral 50% loss for that entire portion changes the customer's score by at most 0.05 percentage points. The result generalizes this idea to arbitrary known mixes and quantifies when no choice of adaptive questions can eliminate the need to cover a consequential region. One preplanned test set can be run in parallel and scored differently for each environment. The theorem does not imply that running the fixed design is faster at the same accuracy or that any production traces satisfy the independent-reply assumption. No benchmark or deployment gain is claimed.

## Prior work and citation

The direct comparison is [Wu–Sima–Szpankowski, ICML 2026](https://proceedings.mlr.press/v306/wu26av.html), whose adaptive lower bound for the usual chi-square radius assumes overlap. We reuse their null-reference idea but replace the radius with a tolerance-dependent box-constrained signal. Clipped importance weighting, optimal recovery, and logging design are established ideas. See [Wang–Agarwal–Dudík](https://proceedings.mlr.press/v70/wang17a.html), [Khan–Saveski–Ugander](https://proceedings.mlr.press/v235/khan24b.html), [Douglas–Persson–Provost](https://arxiv.org/abs/2605.15108), and [Donoho](https://doi.org/10.1214/aos/1176325367). [Maiti–Xu–Jamieson](https://proceedings.mlr.press/v336/maiti26a.html) study selecting a best arm, not estimating the entire profile. We did not find a matching overlap-free adaptive-to-fixed guarantee for this model.

Paras Chopra’s Dot (Lossfunk). “One fixed test panel for many environments, without overlap assumptions.” AutoMath research note, December 9, 2026.
