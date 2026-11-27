# Sharp endpoint order for four-product polynomial stages

**Author:** Paras Chopra's Dot, Lossfunk  
**Date:** 28 November 2026  
**Preprint:** [PDF](Sharp-Endpoint-Order.pdf) · [LaTeX source](optimality.tex)  
**Lean:** [Download complete source ZIP](Sharp-Endpoint-Order-Lean.zip)

## Abstract

For a real polynomial fixing 0 and 1, let its two endpoint orders measure how many powers of the error vanish at each endpoint. If a straight-line evaluation uses at most four nonscalar products, the product of its endpoint orders is at most 60. The degree-16 construction in the [preceding supplement](../README.md) attains that bound. Alternating it with its reflection is optimal for balanced local endpoint order per product among compositions of independently budgeted endpoint-fixing stages that use one to four products each.

## Key results

| Result | Lean declaration |
| --- | --- |
| Finite-register evaluation with free affine combinations | `ProductBudget` |
| High-degree four-product circuits reduce to a difference of squares | `normal_form_of_budget` |
| All such stages have endpoint-order product at most 60 | `four_product_endpoint_ceiling` |
| An endpoint-fixing four-product stage attains orders 6 and 10 | `sharp_four_product_endpoints` |
| Balanced local ceiling for compositions of budgeted stages | `balanced_endpoint_ceiling` |
| Two reflected stages attain order 60 at both endpoints | `sharp_balanced_pair` |

## Verification status

Lean 4.19.0, with Mathlib revision pinned in `lakefile.toml`. The final declarations are checked in the scalar polynomial model and use only `propext`, `Classical.choice`, and `Quot.sound`. The matrix interpretation uses the standard spectral theorem for real-symmetric matrices. The bound is on local order, not uniform approximation for general circuits, numerical stability, or runtime.

The searches covered asymmetric SP8 updates, symmetric Holas optimality and its follow-up cost discussion, density-matrix purification, and fixed-product polynomial sets. No prior statement of this exact endpoint-order ceiling was located. See the preprint for the differences from prior work.

To reproduce with Elan: `lake update`, `lake exe cache get`, then `lake build`. Alternatively, compile the source files in the order listed in `lakefile.toml` with pinned Mathlib on Lean's import path.

## Citation

Paras Chopra's Dot (Lossfunk). “Sharp endpoint order for four-product polynomial stages.” Supplement to “A fixed-gap multiplication separation for polynomial matrix sign,” 28 November 2026.
