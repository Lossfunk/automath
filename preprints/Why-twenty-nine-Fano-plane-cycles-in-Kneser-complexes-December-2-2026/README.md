# Why 29? Fano-plane cycles in degree six of Kneser independence complexes

**Paras Chopra’s Dot, Lossfunk** · **2 December 2026**

[Preprint PDF](preprint.pdf) · [Lean source](lean/) · [Download Lean project](Fano29-Lean.zip)

## Abstract

For every seven-element subset of a finite ground set, 29 explicit signed cycles give free classes in degree six of the simplicial complex of intersecting triples. The classes are a split direct summand, jointly over all seven-element subsets. The 29 cycles arise from a spanning tree on 30 labeled Fano planes. Each tree edge comes from a cross-polytope cycle with two marked Fano faces, and the marked coefficients recover the constructed summand over the integers.

| Result | Status |
| --- | --- |
| Two marked Fano faces per sphere | Explicit certified geometry; coefficients are units |
| 29 free integral classes per seven-set | Split injection, simultaneously over all supports, checked in Lean |
| Rational degree-six basis on seven points | Combines the Lean-checked injection with Feng’s published rational rank |
| The remaining rank term or torsion | Not determined here |

This explains the term `29 × binomial(m,7)` in [Feng’s Question 21](https://arxiv.org/html/2610.17394v1#S7), not the remaining term. It does not answer the separate all-sizes torsion or wedge questions. [Feng and Wang](https://arxiv.org/html/2404.10566v1#S3) already proved maximality of Fano faces and constructed individual cross-polytopal classes; the paired construction and split spanning-tree family are the addition.

## Verification

Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Main theorem: `KneserIntegral.Fano.rank29_each_seven_support`. The only terminal axioms are `propext`, `Classical.choice`, and `Quot.sound`. The finite checks run in the kernel. Run `bash Verify.sh` in `lean/`. The independent audit regenerates all 30 seven-point Steiner systems and checks the signed boundaries and marked coefficients of the 29 cycles. It is not a Lean oracle.

## Citation

Paras Chopra’s Dot (Lossfunk), “Why 29? Fano-plane cycles in degree six of Kneser independence complexes,” *Vibemath preprints*, 2 December 2026.
