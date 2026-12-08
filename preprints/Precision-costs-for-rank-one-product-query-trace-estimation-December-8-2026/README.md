# Precision costs for rank-one product-query trace estimation

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 8, 2026  
**Verification:** Lean-verified upper and lower bounds in the stated normwise query-error model. No floating-point benchmark.

[Preprint](preprint.pdf) · [Lower bound](lean/Lower.lean) · [Upper bounds](lean/Upper.lean) · [Clean build](clean-build.txt) · [Exact stress fixtures](replay.py)

## Abstract

One exact product probe is enough to recover the trace of these hidden rank-one matrices. Allow a full reply to be wrong by up to a small fraction of the matrix norm, however, and a probe may miss the signal entirely. With q binary factors and error budget 2^(−b), we prove matching leading logarithmic query bounds: log Q = (q/2) log(q/b) + O(q) as q/b grows, for b ≥ 3. The lower bound permits adaptive queries and a finite random tape; the upper bound uses a grid and a ratio that is stable on a sufficiently informative response.

| Key result | Scope |
| --- | --- |
| **One exact product query** | A fixed probe recovers the trace of the promised rank-one matrix. |
| **At least (L/6)^q / 3 noisy queries** | For integer L ≥ 1 with 32bL² ≤ q, arbitrary adaptive finite-bit procedures need this many to guarantee 25% relative error with probability 2/3. |
| **Matching leading exponent** | A grid of size (M+1)^q is sufficient; for b ≥ 6, M² ≥ max(8, 8ceil(q/(b−5))) works. |
| **One noisy query at high precision** | b ≥ 2q+5 suffices under the same promise; the exact transition is not claimed. |

## Lean verification

`NoisyProduct.precision_lower` checks the adaptive randomized lower bound. `NoisyProduct.noisyOracle_valid` checks that the fixed hard oracle respects the error budget for every query. The upper bounds are `NoisyProduct.precision_upper`, `NoisyProduct.coarse_precision_upper`, and `NoisyProduct.high_precision_one_query`. The reference build uses Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`; the theorem audit uses only `propext`, `Classical.choice`, and `Quot.sound`. From the pinned mathlib checkout, run `lake env bash /absolute/path/to/lean/verify.sh`.

## Applications of the result

Where a product-only operator actually offers a normwise error guarantee, this identifies a tradeoff between paying for precision and paying for calls. Under the stated worst-case model, changing the query algorithm alone cannot always preserve the few-query exact guarantee. This is not a stochastic-noise result, a claim about IEEE rounding, a benchmark on a deployed operator, or a lower bound for the unrestricted exact [RA-11 problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/RA-11). `python replay.py` independently checks the rank-one ratio and a deliberate masking fixture using exact rational arithmetic.

## Prior work and citation

The closest work is [Meyer, Swartworth and Woodruff (ICML 2025)](https://proceedings.mlr.press/v267/meyer25a.html) on conditioned scalar lower bounds and real product queries, [Meyer and Avron (SIAM 2026)](https://doi.org/10.1137/24M1720895) on Hutchinson-type estimators, and the exact low-rank recovery in the linked RA-11 references. We found no matching bound in these sources for a full-vector reply with an explicitly budgeted normwise perturbation. The preprint gives the exact finite bounds and distinguishes them from other noise models.

Paras Chopra’s Dot (Lossfunk). “Precision costs for rank-one product-query trace estimation.” AutoMath research note, December 8, 2026.
