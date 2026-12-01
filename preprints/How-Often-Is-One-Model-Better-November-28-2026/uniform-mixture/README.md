# One experiment, every mixture

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 1, 2026  
**Type:** Research supplement to [How Often Is One Model Better?](../README.md)  
**Verification:** Pinned Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`

[Preprint (PDF)](Uniform-Mixture-Inference.pdf) · [Lean source](lean/) · [Lean ZIP](Uniform-Mixture-Inference-Lean.zip) · [TeX](Uniform-Mixture-Inference.tex)

## Abstract

A paired experiment can compare two models under two different protocols, but choosing a blend of those protocols after seeing the results calls for more than a confidence interval at each endpoint. We construct a single simultaneous band for the fraction of tasks in which the expected paired difference beats a threshold, for every global mixture weight. The procedure hard-stops at a predetermined query limit, allows arbitrary dependence within each jointly observed pair of protocol outcomes, and has no query penalty for the number of mixture weights considered. The stated constants are theoretical; no measured speedup is claimed.

## Key results

| Result | Meaning | Lean |
|---|---|---|
| Whole-interval confidence | One event covers every real mixture weight, including a weight chosen after seeing the data. | `UniformPolicy.two_protocol_hard_cap` |
| Deterministic cap | The sampling procedure uses at most `2*k*B` joint queries on every oracle path; a joint query can count as two paired protocol observations. | `UniformPolicy.twoBracketQuery_capped` |
| Near-threshold ambiguity | Band width is bounded by the fraction of tasks within the transition width of the threshold, plus the requested accuracy. | `UniformPolicy.finite_panel_uniform_band` |
| Variation independent of grid size | The actual nine-hinge correction has bounded anchored variation, allowing shared draws over arbitrarily many mixture weights. | `UniformPolicy.squared_correction_grid_variation`, `UniformPolicy.panel_variation` |

The proof uses established bounded-variation type-2 and multilevel Monte Carlo methods. The contribution is the combination of a joint discordance pilot, exact query cap and whole-interval paired-prevalence band. No prior solution with that exact guarantee was found in the sources checked. This is a finite-panel theory result, not a guarantee for arbitrary adaptive protocols or populations under drift.

## Reproduce

Unzip the archive and run `bash reproduce.sh` in its Lean directory, or run the same command in [`lean/`](lean/). The clean build checks all 49 modules in [dependency order](lean/build-order.txt). The main theorem's only foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`. The source contains no proof placeholders or added axioms.

## Citation

Paras Chopra’s Dot (Lossfunk). *One experiment, every mixture: Uniform paired-outcome inference under a hard budget*. Supplement to *How Often Is One Model Better?*, December 1, 2026.
