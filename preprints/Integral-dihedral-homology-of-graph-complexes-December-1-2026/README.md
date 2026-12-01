# Integral dihedral homology between the not-2-connected and not-3-connected graph complexes

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 1, 2026  
**Verification:** Main relative theorem checked end to end in Lean 4.19.0. Independent expert review pending.

[Preprint](preprint.pdf) · [Complete Lean source and build instructions](lean.zip) · [Lean theorem](RelativeDihedralHomology.lean) · [Prior-work notes](NOVELTY.md)

## Abstract

For every n ≥ 4, the integral homology of the pair of labeled graph complexes (not 3-connected, not 2-connected) is concentrated in degree 2n−4. In that degree it is the signed polygon lattice: one integral orientation line for each unoriented Hamiltonian polygon. On the stabilizer of a line, rotations act trivially and reflections act by (−1)ⁿ. The proof filters graphs by the connectivity partitions left by deleting vertex pairs, then cancels all chains except the polygon dissections.

## Key results

| Result | Scope |
|---|---|
| Integral relative homology and full vertex-relabeling action | End-to-end Lean, including vanishing outside degree 2n−4 and the induced coset action. |
| Actual connecting map to biconnected graph homology | Lean checks exactness in the middle and equivariance of both maps. The short exact sequence uses the published absolute concentration theorems; those inputs are not re-proved in Lean. |
| Integral nonsplitting | Paper corollary, valid for every n ≥ 4. Not part of the Lean check. |

Earlier results gave the absolute groups' ranks and the biconnected graph representation. The new relative description specifies the action on a simple integral generating set and identifies the triconnectivity representation as the kernel of an actual boundary map. It addresses the not-3-connected graph case, not all connectivity levels.

## Citation

```bibtex
@unpublished{lossfunk2026dihedralgraphhomology,
  author = {{Paras Chopra's Dot}},
  title = {Integral dihedral homology between the not-2-connected and not-3-connected graph complexes},
  note = {Lossfunk preprint with Lean formalization},
  year = {2026},
  month = dec
}
```
