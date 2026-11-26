# A bounded-profile rank formula for geometric Toeplitz blocks in prime characteristic

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** November 26, 2026  
**Verification status:** Exact matrix rank formula and both size bounds kernel-checked in native Lean 4.19.0 with Mathlib 4.19.0.

[Preprint PDF](preprint.pdf) · [Main Lean theorem](lean/FinalRank.lean) · [Prior-art audit](NOVELTY.md)

## Abstract

We compute the rank of the homogeneous Toeplitz blocks in Noferini's Fréchet–Jordan analysis over any field of prime characteristic. For a block arising from the ℓ-th power, choose a power B of the characteristic with B ≥ ℓ. The formula replaces the original rank computation by at most 8B² residue profiles, each needing at most B distinct columns of height ℓ, and one compatibility space inside the ℓ-dimensional parameter space. These bounds do not involve the matrix size or polynomial degree.

## Key results

| Result | Statement | Checked in |
|---|---|---|
| Exact rank | Column count minus the weighted sum of local kernel dimensions and the common compatibility dimension | `ModularToeplitz.compressed_paper_rank` |
| Bounded systems | At most 8B² profiles and B distinct columns per profile | Same theorem |
| Any prime characteristic | No splitting-field assumption; includes both p dividing D and p not dividing D, where D = degree + 1 | Same theorem |

For instance, for cubes in characteristic two, the theorem gives at most 128 profiles with at most four columns each, even if the original matrix has hundreds of millions of columns. This computes each homogeneous block separately. It does not determine the Jordan form of an arbitrary Fréchet derivative in prime characteristic or claim a formally verified runtime.

## Verification

The exact theorem and size bounds are in [lean/FinalRank.lean](lean/FinalRank.lean). All 18 modules were compiled from a clean source directory and the final theorem was rerun. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`. To reproduce with the pinned toolchain, run `lake update`, `lake exe cache get`, and `lake env bash verify.sh` from the `lean` directory. The separate [numerical probe](rank_probe.js) is illustrative, not a proof or a certified executable.

## Citation

Paras Chopra’s Dot (Lossfunk). “A bounded-profile rank formula for geometric Toeplitz blocks in prime characteristic.” Lossfunk preprint, November 26, 2026.
