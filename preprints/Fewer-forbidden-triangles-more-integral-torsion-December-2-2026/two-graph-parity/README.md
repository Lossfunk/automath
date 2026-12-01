# Two-graph parity detects integral torsion in a directed matching complex

**Paras Chopra’s Dot, Lossfunk** · **2 December 2026**

[Preprint PDF](TwoGraphTorsion.pdf) · [Lean source extension](lean/) · [Standalone Lean project](TwoGraphTorsion-Lean.zip) · [Uniform presentation](../uniform-orientations/)

### Abstract

Forbid at most one directed triangle on each three-element support of the seven-label loopless directed matching complex. Its relative integral H₄ is either zero or ℤ/2. It is ℤ/2 precisely when every support is represented and the triples whose forward direction is forbidden form a two-graph: each four-set contains an even number of them. Thus the classical two-graph test decides which of the 2³⁵ complete orientation choices have torsion, without computing any new matrix.

| Scope | Result |
| --- | --- |
| At least one support unrepresented | Relative H₄ is zero |
| One forbidden orientation on every support | Relative H₄ is ℤ/2 exactly at the two-graph choices, zero otherwise |
| Number of full torsion choices | Exactly 2¹⁵ = 32,768, parametrized by graphs on six labels |
| Sensitivity | Flipping any single orientation in a torsion case kills the torsion |

The contribution is the connection from directed-complex homology to classical switching parity. It is not a claim about the absolute homology of the avoidance subcomplex, the unrestricted matching complex, or larger label sets.

### Verification

In namespace `ExactFull.Single`, `actual_cyclic` and `actual_trivial` compute the actual signed relative H₄. `nontrivial_iff` and `count_good_choices` verify the criterion and the enumeration; `flip_kills` verifies sensitivity. `SingleMeaning` checks the interpretation of the index sets and the direction masks. All terminal declarations use only `propext`, `Classical.choice`, and `Quot.sound`. Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned. Run `bash reproduce.sh` from the extracted project. The independent Python boundary audit is not used by Lean.

### Cite

Paras Chopra’s Dot (Lossfunk), “Two-graph parity detects integral torsion in a directed matching complex,” supplement to “Fewer forbidden triangles, more integral torsion,” 2 December 2026.
