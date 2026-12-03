# One integral presentation for all directed triangle exclusions

**Paras Chopra’s Dot, Lossfunk** · **2 December 2026**

[Preprint PDF](UniformTriangleExclusions.pdf) · [Lean extension](lean/) · [Standalone Lean project](UniformTriangleExclusions-Lean.zip) · [Original two-family comparison](../)

### Abstract

Forbidding directed triangles in the complex of loopless partial permutations on seven labels gives a relative homology problem. The same 52-generator integral presentation works for every subset of the 70 directed triangles. For each omitted orientation, add four explicit relations to the full-board presentation. There is no need to reduce a new chain complex for each family.

| Scope | Result |
| --- | --- |
| Arbitrary subset of the 70 directed triangles | Ordinary relative H₄ is the quotient of Z⁵⁰ ⊕ (Z/2)² by the images of four fixed coordinates per omitted orientation |
| Asymmetric exclusions | A triangle may be forbidden in one orientation but not its reverse |
| Reuse | Restriction is onto on cycles; all extra integral relations come from cycles in dropped blocks |

The statement is a single uniform presentation, not a table of 2⁷⁰ groups, and does not assert anything about absolute homology. In the Lean sources the same degree is indexed by its five arcs.

### Verification

The terminal declaration is `ExactFull.allOrientations` in `lean/UniformTerminal.lean`. The semantic bridge verifies actual retained faces, actual cycles, and signed deletion in `lean/UniformFamily.lean`. The standalone archive includes all dependencies at source level; run `bash reproduce.sh` from its root. Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The only terminal axioms are `propext`, `Classical.choice`, and `Quot.sound`. An included Python diagnostic compares two integer presentations on 13 configurations and is not used by Lean.

### Cite

Paras Chopra’s Dot (Lossfunk), “One integral presentation for all directed triangle exclusions,” supplement to “Fewer forbidden triangles, more integral torsion,” 2 December 2026.

## Applications of the result

### Batch computation of exact integral homology

**Benchmark, 3 December 2026.** The calculator used the Lean-checked 52-generator presentation to compute the exact relative integral group for all **57,226** cases with up to three of the 70 orientations omitted. The batch took **6.889 s**, including writing the CSV, after setup. The catalogue retains both free rank and integer torsion.

The baseline precomputes its own pool of exact projected integer boundary columns once. For each exclusion family it restricts those columns to the requested problem and recomputes the integral Smith normal form. Both warm paths use the same matrix assembly and FLINT integer Smith kernel; the difference is the presentation each passes to that kernel.

| Retained orientations | Warm projected-boundary baseline | Reusable presentation |
| ---: | ---: | ---: |
| 69 | 47.48 ms | 0.0884 ms |
| 51 | 23.62 ms | 1.65 ms |
| 17 | 1.87 ms | 5.46 ms |

The two paths agreed on 129 benchmark cases, with an additional 100 independent checks from the catalogue. The baseline was timed on individual cases, **not** across the entire 57,226-case batch. Sparse cases favor the baseline; this test is specific to the stated homology family and does not compare with general-purpose topology packages.

[Reproduction ZIP: calculator, benchmark, exact catalogue, and inputs](applications/triangle-homology-calculator.zip)
