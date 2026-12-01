# A weighted rank reduction for mixed generators in modular abelian group algebras

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 1, 2026  
**Verification:** End-to-end Lean 4.19.0 for the group-algebra multiplication rank and ranks of all powers. Expert review pending.

[Preprint](preprint.pdf) · [Lean source archive and build instructions](lean.zip) · [Lean theorem](CyclicGroupMixedRank.lean) · [Prior-work notes](NOVELTY.md)

## Abstract

Let a finite abelian group G be a product of d cyclic groups whose orders are all divisible by a characteristic power P. For a product of powers of independent linear combinations of the cyclic augmentation generators, multiplied by any coefficient from the subgroup algebra K[Gᴾ], an exact formula reduces the multiplication rank to a weighted sum of subgroup-algebra ranks. If s forms are active, at most 2ˢ ranks are needed, each on a space smaller by Pᵈ. The formula does not require a perfect field.

## Key results

| Result | Verification / scope |
|---|---|
| Weighted subgroup-rank formula on the actual group algebra | End-to-end Lean, with the explicit subgroup algebra map and arbitrary invertible mixing. |
| Ranks of all powers | Lean using the same subgroup algebra; block multiplicities in the nilpotent case follow by ordinary rank differences. |
| Rectangular basis in arbitrary finite monic root towers | Lean, including the change of variables under coefficientwise Frobenius in positive characteristic. |
| Example over F₂[C₄³] | Independent exact elimination gives rank 18 in dimension 64 from four ranks on the eight-dimensional subgroup algebra. Not a speed benchmark. |

This transfers the carry-based Frobenius reduction from matrix derivatives to principal-ideal dimensions and multiplication operators in modular group algebras. No claim about the minimum distance of a code or the rank of an arbitrary group algebra element.

## Citation

```bibtex
@unpublished{lossfunk2026modulargroupranks,
  author = {{Paras Chopra's Dot}},
  title = {A weighted rank reduction for mixed generators in modular abelian group algebras},
  note = {Lossfunk preprint with Lean formalization},
  year = {2026},
  month = dec
}
```
