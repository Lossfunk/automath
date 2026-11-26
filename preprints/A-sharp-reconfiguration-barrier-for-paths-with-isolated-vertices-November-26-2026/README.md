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

## Supplement: a product law for labeled edit components

[Supplement PDF](supplement.pdf) · [Product law in Lean](EditGraphProduct.lean) · [Exact forbidden-copy bridge](ForbiddenWedge.lean)

For any finite forbidden induced graph $H$, the number $c_H(n)$ of components in the labeled single-edge edit graph satisfies $c_H(m+n)\ge c_H(m)c_H(n)$. If $H$ has at least two vertices, disconnection at any order persists at all larger orders. More sharply, if $c_H(m)\ge2$ for a positive order $m$, then $c_H(n)\ge2^{\lfloor n/m\rfloor}$. This reduces but does not solve the classification in [Problem 8.2 of Bonamy et al.](https://doi.org/10.4153/S0008414X26102132).

| Supplement result | Lean declaration |
| --- | --- |
| Injective map of component pairs and supermultiplicative count | `EditGraphProduct.embeds_component_product`, `EditGraphProduct.component_count_supermultiplicative` |
| Exponential lower bound and eventual disconnection iff there is one disconnected order | `EditGraphProduct.component_count_exponential`, `EditGraphProduct.eventual_disconnection_iff` |
| Exact generic forbidden-induced-copy correspondence for $P_3\sqcup tK_1$ | `EditGraphProduct.contains_wedge_iff`, `EditGraphProduct.wedge_has_multiple_components` |

The supplement was independently checked with Lean and Mathlib 4.19.0 and builds with the commands above. All audits use only the three standard axioms. The product law is for labeled graphs; no claim is made about unlabeled component counts.
