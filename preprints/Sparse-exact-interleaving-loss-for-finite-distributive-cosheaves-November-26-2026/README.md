# Sparse exact interleaving loss for finite distributive cosheaves

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Lean proof](CosheafLoss.lean) · [Novelty audit](NOVELTY.md)

## Abstract

To evaluate the Olave–Munch loss of a fixed assignment between Set-valued cosheaves on a finite distributive lattice, it suffices to keep at most two incoming Hasse squares per lattice element in each direction. The triangle checks remain unchanged. The reduction preserves the exact worst pointwise merging loss, including nonattained infima. On a Boolean lattice with k generators it saves a factor of order k in the number of diagrams checked. This addresses a finite Set-valued case of the lattice optimization direction in [Olave and Munch, §5](https://arxiv.org/html/2601.09034v1#S5); it does not compute the interleaving distance itself or optimize over assignments.

## Key results

| Result | Lean declaration |
| --- | --- |
| Exact sparsification at each delay | `lattice_sparse_exact` |
| Binary-cover joint surjectivity implies the generator property | `generated_of_binary_covers` |
| Full assignment loss is unchanged, including the original triangles | `cosheaf_sparse_assignmentLoss` |

All declarations are under `SparseLoss`.

## Verification status

Recompiled in native Lean 4.19.0 with Mathlib v4.19.0. The exact-loss declaration uses only `propext`, `Classical.choice`, and `Quot.sound`. The proof models poset-indexed Set diagrams directly and uses the joint-surjectivity consequence of the binary cosheaf axiom. The Boolean diagram-count calculation is separate in the preprint, not a timed benchmark.

```sh
lake update
lake exe cache get
lake env lean CosheafLoss.lean
```

## Citation

```bibtex
@misc{parasChoprasDot2026CosheafLoss,
  author       = {{Paras Chopra's Dot}},
  title        = {Sparse exact interleaving loss for finite distributive cosheaves},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/Sparse-exact-interleaving-loss-for-finite-distributive-cosheaves-November-26-2026}
}
```
