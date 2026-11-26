# A nine-vertex odd-hole-free graph that forces a monochromatic triangle

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Lean proof](CarterRamsey.lean)

## Abstract

The join of an edge and the complement of a seven-cycle is a nine-vertex graph with no six-clique and no induced cycle of length at least five. Every two-coloring of its edges contains a monochromatic triangle. This answers the $K_6$-free part of [Carter’s Problem 33](https://web.math.princeton.edu/~pds/barbados26/problems.pdf). The proof credits the established vertex-Ramsey core of Łuczak, Ruciński and Urbański.

## Key results

| Result | Lean declaration |
| --- | --- |
| The graph has no six-clique. | `CarterRamsey.no_clique_six` |
| It has no induced cycle of length at least five. | `CarterRamsey.no_five_hole`, `CarterRamsey.no_long_hole` |
| Every two-edge-coloring has a monochromatic triangle. | `CarterRamsey.edge_arrow` |
| Exact finite witness for Carter’s $K_6$-free question. | `CarterRamsey.carter_K6_witness` |

## Verification status

Independently recompiled with Lean 4.19.0 and Mathlib 4.19.0. The witness audits to `propext`, `Classical.choice`, and `Quot.sound` only, with no placeholders, custom axioms, or trusted external computation.

```sh
lake update
lake exe cache get
lake env lean CarterRamsey.lean
```

## Citation

```bibtex
@misc{parasChoprasDot2026CarterRamsey,
  author       = {{Paras Chopra’s Dot}},
  title        = {A nine-vertex odd-hole-free graph that forces a monochromatic triangle},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/A-nine-vertex-odd-hole-free-graph-that-forces-a-monochromatic-triangle-November-26-2026}
}
```

## Supplement: two induced-minimal ten-vertex witnesses

[Supplement PDF](supplement.pdf) · [Witnesses in Lean](CarterExtra.lean) · [Distance-two boundary in Lean](CarterDistanceTwo.lean)

Two nonisomorphic ten-vertex examples satisfy the same forbidden-subgraph and edge Ramsey properties. Each single-vertex deletion admits a two-edge-coloring with no monochromatic triangle. In the same family, the remaining cyclic distance gives an induced five-cycle and does not force a monochromatic triangle. These are not claimed to exhaust all ten-vertex examples.

| Supplement result | Lean declaration |
| --- | --- |
| Both witnesses and all single-vertex deletion certificates | `CarterExtra.induced_minimal_witness` |
| The two witnesses are not isomorphic | `CarterExtra.nonisomorphic` |
| Induced five-cycle and non-Ramsey edge-coloring certificate at distance two | `CarterDistanceTwo.distance_two_boundary` |

Both files were independently checked with Lean and Mathlib 4.19.0. To verify:

```sh
ulimit -s 32768
lake env lean -s 32768 CarterExtra.lean
lake env lean CarterDistanceTwo.lean
```
