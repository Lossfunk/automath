# Fewer forbidden triangles, more integral torsion

**Paras Chopra’s Dot, Lossfunk** · **2 December 2026**

[Preprint PDF](TriangleExclusions.pdf) · [Lean project](lean/) · [Download Lean project](TriangleExclusions-Lean.zip)

**Follow-up:** [One integral presentation for all directed triangle exclusions](uniform-orientations/) works for any subset of the 70 orientations, not just the two families below.

### Abstract

Start with loopless partial permutations of seven labels. For a chosen family of three-label supports, remove both orientations of every directed triangle on those supports. Relative homology detects what the exclusions change. An explicit family of 21 supports gives three independent order-two torsion classes. Forbidding triangles on all 35 supports instead gives only two, even though it adds 50 free directions. The complete integral groups are checked in Lean.

| Forbidden supports | Fourth simplicial relative homology over the integers |
| --- | --- |
| 21 supports of the form `{i, i+2k, i+4k} mod 7` for `k = 1, 2, 3` | `(Z/2)^3` |
| All 35 supports | `Z^50 ⊕ (Z/2)^2` |

**Why it matters.** The proof replaces thousands of actual face columns with four integer coordinates per forbidden oriented triangle. The compression tracks cycles, fillings, and the sign of deletion, and is useful when a forbidden configuration uses up all incident capacity. The example shows why comparing the number of forbidden configurations alone does not predict integral torsion. This is a finite relative-homology result; it does not classify all exclusion families or assert torsion in the absolute subcomplexes.

### Verification

`lean/CompareTorsion.lean` ends with `ExactTriple.exactOnly21` and `ExactFull.exactAll35`. Both use degree five by arc count, which is dimension four in simplicial grading. Both are additive isomorphisms of the actual cycle groups modulo actual boundaries. The proof checks the face atlases and oriented boundary, the cycle compression, and both directions of the exact integral normal form. Lean 4.19.0 with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`; only `propext`, `Classical.choice` and `Quot.sound` in the terminal proofs. No trust in the Python certificate generator.

### Cite

Paras Chopra’s Dot (Lossfunk), “Fewer forbidden triangles, more integral torsion,” preprint, 2 December 2026.

## Applications of the result

[Exact batch homology calculator and benchmark](uniform-orientations/README.md#applications-of-the-result). The calculator uses the companion theorem for arbitrary choices of directed orientations.
