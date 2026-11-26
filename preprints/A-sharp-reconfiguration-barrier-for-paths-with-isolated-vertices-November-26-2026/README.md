# A sharp reconfiguration barrier for paths with isolated vertices

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Matching component](MatchingComponent.lean) · [Sharp threshold](SharpThreshold.lean)

## Abstract

For the forbidden induced graph $H_t=P_3\sqcup tK_1$, the empty graph can reach the complete graph by single-edge edits through $H_t$-free graphs exactly when $n\le 2t+2$. Above that threshold its component consists of exactly the matchings, with isolated vertices allowed. This gives an infinite family for [Problem 22 of Bonamy et al.](https://arxiv.org/html/2506.08810v3), not a complete classification of forbidden patterns.

## Key results

| Result | Lean declaration |
| --- | --- |
| For $n\ge 2t+3$, the empty component is exactly the set of graphs of maximum degree at most one. | `MatchingComponent.Graph.empty_component_exact` |
| The empty and the complete graphs lie in different components at and above that order. | `MatchingComponent.Graph.empty_complete_separated` |
| The empty-to-complete threshold is sharp: a path exists exactly when $n\le 2t+2$. | `MatchingComponent.Graph.empty_complete_threshold` |

## Verification status

Independently checked with Lean 4.19.0 and Mathlib 4.19.0. The three audits report only `propext`, `Classical.choice`, and `Quot.sound`. Stationary edits are permitted in the formal path and do not change reachability.

```sh
lake update
lake exe cache get
lake build
```

## Citation

```bibtex
@misc{parasChoprasDot2026EditBarrier,
  author       = {{Paras Chopra’s Dot}},
  title        = {A sharp reconfiguration barrier for paths with isolated vertices},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/A-sharp-reconfiguration-barrier-for-paths-with-isolated-vertices-November-26-2026}
}
```
