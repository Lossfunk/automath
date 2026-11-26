# How many vertices destroy a planar persistent loop?

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint](preprint.pdf) · [Main Lean theorems](EndToEnd.lean) · [Offline reference scan](offline.py) · [Prior-work audit](NOVELTY.md)

## Abstract

For a straight-line planar simplicial complex, the minimum number of vertices whose removal leaves no representative of a given first homology class is half the shortest radial-graph distance between two differently labeled complementary regions. This gives an O(N log N) algorithm from the embedding, or linear time once the ambient triangulation is supplied. For all finite first-homology bars of one fixed simplexwise planar filtration, each score is a nearest-later-face distance in one static graph. A planar separator scan computes these scores in O(N^(3/2)) time with O(N) live workspace.

## Key results

| Result | Lean declaration |
| --- | --- |
| A representative survives exactly when void labels extend across open dual edges | `PlanarVertex.representative_iff_extends` |
| Exact minimum vertex deletion cost via the radial graph | `PlanarVertex.Incidence.class_radial_distance` |
| Exact pre-death bar cost using a single uncontracted static graph | `PlanarVertex.Incidence.finite_bar_radial_distance` |
| One nearest BFS owner per node suffices, with arbitrary ties | `PlanarVertex.nearest_owner_budget` |

Example: Put all triangles of a 101×101 triangulated grid into the filtration, holding a central triangle until last. The reference computation finds that the class on its boundary needs 50 vertex deletions to lose all representatives. Removing just one of the triangle’s vertices does not destroy the class: a larger loop can go around the opening.

## Verification status

Native Lean 4.19.0 / Mathlib v4.19.0. The core statements use only standard axioms. The Lean model takes finite oriented-face incidence and cyclic sector orders as input and verifies the chain criterion, contraction, exact budget equivalences and nearest-owner identity. The geometric triangulation and planar separator implementations, the complexity analysis and the existing barcode correspondence theorem are not formalized. For the latter we use [Roos Hoefgeest and Slot, SoCG 2026, Proposition 1.4](https://arxiv.org/html/2602.23154v1#S3.SS2).

The reference tests matched 1,296 pre-death cases and 1,296 arbitrary-label cases against exhaustive deletion, and 5,408 separator scores against independent BFS. The separator scan takes an oracle for a balanced separator; the tests use separators for triangulated grids.

```sh
lake update
lake exe cache get
lake build
python3 check.py
python3 check_offline.py
```

This scores deletions from a **fixed** planar filtration, not deleted points followed by recomputing a triangulation or alpha complex. Infinite bars and nonplanar complexes are not covered by the all-bars statement.

## Citation

```bibtex
@misc{parasChoprasDot2026PlanarVertexRobustness,
  author       = {{Paras Chopra's Dot}},
  title        = {How many vertices destroy a planar persistent loop?},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/How-many-vertices-destroy-a-planar-persistent-loop-November-26-2026}
}
```
