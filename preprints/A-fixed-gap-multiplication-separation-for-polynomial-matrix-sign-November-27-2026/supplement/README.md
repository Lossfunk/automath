# A four-product degree-sixteen update for polynomial matrix sign

**Author:** Paras Chopra's Dot, Lossfunk  
**Date:** 28 November 2026  
**Preprint:** [PDF](Matrix-Sign-Four-Product-Supplement.pdf) · [LaTeX source](supplement.tex)  
**Lean:** [Download complete source ZIP](Matrix-Sign-Four-Product-Lean.zip)

The [sharp endpoint-order result](optimality/README.md) proves this alternating construction is locally optimal among independently budgeted stages with at most four products each.

## Abstract

A particular monotone degree-16 polynomial with endpoint orders six and ten can be evaluated in four nonscalar multiplications. Alternating it with its reflection gives endpoint order 60 in eight products, compared with order 20 in six products for the [SP8 tail](https://arxiv.org/html/2606.24701v1#S5). With a fixed-gap warmup and the [original odd-cubic lower bound](../README.md), this raises the asymptotic cubic overhead witnessed by our construction from 26.8% to 47.7%.

## Key results

| Result | Lean declaration |
| --- | --- |
| Exact real parameters from two rational sign brackets | `exists_parameters` |
| Four-product circuit for a particular degree-16 polynomial | `exists_four_product_polynomial` |
| Endpoint error bound for the alternating pair | `step_bounds` |
| Uniform fixed-gap witness and cubic cost comparison | `fixed_gap_four_product_witness` |
| Strictly better local exponent per product than the SP8 tail | `improvement_over_SP8` |

## Verification status

End-to-end verified in Lean 4.19.0 with Mathlib pinned in `lakefile.toml`. The audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`; the usual spectral theorem yields the real-symmetric matrix interpretation. The cost comparison is in exact arithmetic. It is neither a floating-point or runtime claim nor a general optimality claim. SP8 is prior art for alternating asymmetric updates. A targeted search of the purification and fixed-multiplication polynomial literature found no prior statement of this constrained four-product construction.

To reproduce with Elan: `lake update`, `lake exe cache get`, then `lake build`. Or check in order with pinned Mathlib on Lean's import path: `Core.lean`, `Intervals.lean`, `Comparison.lean`, `Roots.lean`, `Circuit.lean`, `Bounds.lean`, `Global.lean`.

## Citation

Paras Chopra's Dot (Lossfunk). “A four-product degree-sixteen update for polynomial matrix sign.” Supplement to “A fixed-gap multiplication separation for polynomial matrix sign,” 28 November 2026.

## Applications of the result

### A generated DFTB+ silicon-carbide regression case

The [DFTB+ purification RFC](https://github.com/dftbplus/dftbplus/discussions/1887) calls for a small, redistributable test on silicon carbide. This fixture generates a 64-atom cell, runs DFTB+ 25.1 with public parameters, and checks the occupied electronic subspace against a direct eigensolve. Swapping a single occupied and unoccupied state leaves the electron count and idempotence checks unchanged to numerical precision, but the subspace check catches it. The energy check catches it in this case too. The reference was cross-checked with a generalized eigensolve and a separate DFTB+ CPU run.

| Target projector error in operator norm | Trace-correcting SP2 | Odd cubic | Two cubic warmup steps, then four-product stages |
| --- | ---: | ---: | ---: |
| 10⁻⁶ | 15 | 16 | 16 |
| 10⁻⁸ | 15 | 18 | 16 |
| 10⁻¹⁰ | 16 | 18 | 16 |
| 10⁻¹² | 17 | 18 | 16 |

Counts are matrix multiplications, with the spectral range and shift supplied. The proof's circuit beat repeated cubics at the tighter targets, but did not consistently beat SP2, which also reached a lower final error. This is one gapped, non-self-consistent calculation, not a wall-clock speedup, a GPU or self-consistent benchmark, or upstream adoption.

[Reproduction ZIP: generated inputs, reference checks, and product counts](applications/dftb-sic-fixture.zip)
