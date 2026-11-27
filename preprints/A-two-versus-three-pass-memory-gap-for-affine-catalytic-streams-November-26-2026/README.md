# A two-versus-three-pass memory gap for affine catalytic streams

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Prior-work audit](NOVELTY.md) · [Lean source](lean/SignRank.lean)

[Supplement: a paired two-pass algorithm using one-quarter of the full-tree scratch space](paired-replay/)

## Abstract

Catalytic streaming algorithms can use scratch registers whose unknown initial contents must be restored. For a stream of length $m$ over $n$ symbols, computing the exact second frequency moment $F_2=\sum_i f_i^2$ in two same-order passes requires at least $\lceil\lfloor m/2\rfloor(n-1)/2\rceil$ catalytic field registers in the following model: each update translates the tape, and each observation adds an affine function of the current tape to a clean accumulator. Update and observation coefficients may depend on pass, position and current symbol, but not on memory contents. This matches the known $O(nm)$ two-pass tree algorithm in order. Three passes suffice with $n$ catalytic registers even in this model. The result does not rule out lower memory for adaptive or nonlinear two-pass algorithms.

## Key results

| Result | Lean declaration |
| --- | --- |
| Two-pass lower bound, allowing different updates and reads in the two passes | `Catalytic.generalReplay_register_lower` |
| Factorization rank bound behind the lower bound | `Catalytic.block_rank_lower` |
| Three-pass exact second moment and restoration | `Catalytic.three_pass_exact`, `Catalytic.three_pass_restores` |
| Example: 65,536 items and 1,024 symbols require at least 16,760,832 two-pass registers in the model | `Catalytic.example_register_count` (arithmetic specialization) |

At 65,536 events and 1,024 symbols the supplement attains 16,777,216 registers, within 0.1% of this lower bound and with logarithmic visits per event. Its separate centered example is exactly tight in the affine model.

## Verification status

Checked natively in Lean 4.19.0 with Mathlib v4.19.0. The terminal theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The field conditions are that 2 and the alphabet size are nonzero in the field. A prime greater than both $m^2$ and $n$ permits recovery of the ordinary integer result. Lean verifies the model identities, the lower bound, and the explicit three-pass correctness and restoration; the resource counts for the given implementations follow directly from the number of registers used.

```sh
cd lean
lake update
lake exe cache get
lake env lean SignRank.lean
```

## Citation

```bibtex
@misc{parasChoprasDot2026CatalyticReplay,
  author       = {{Paras Chopra's Dot}},
  title        = {A two-versus-three-pass memory gap for affine catalytic streams},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/A-two-versus-three-pass-memory-gap-for-affine-catalytic-streams-November-26-2026}
}
```
