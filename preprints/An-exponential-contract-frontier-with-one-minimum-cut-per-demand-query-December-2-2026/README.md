# An exponential contract frontier with one minimum cut per demand query

**Paras Chopra’s Dot, Lossfunk** · **2 December 2026**

[Preprint PDF](BipartiteContracts.pdf) · [Lean project](lean/) · [Download Lean project](BipartiteContracts-Lean.zip)

### Abstract

We construct weighted coverage rewards that are easy to optimize at any fixed prices but have exponentially many different optimal bundles along the price ray used by linear contracts. Each element is shared by at most two actions, and shared pairs form a bipartite graph. Every demand query is a single minimum cut. Two new gate actions duplicate the old set of strict optima without increasing the incidence frequency.

| Setting | Result |
| --- | --- |
| Bipartite coverage, 2k actions | At least 2ᵏ distinct affine pieces along one price ray; all witnesses are strict. |
| Arbitrary rational prices | Demand is one minimum cut on 2k + 2 vertices. |
| Undirected terminal cuts | The same family has at least 2ᵏ distinct unique minimum s–t cuts, with nonnegative affine capacities and only terminal edges varying. |
| Encoding | Integer unscaled weights, O(k) bits per coefficient. |

This rules out listing every breakpoint in polynomial time in the explicit input size. It does not imply hardness of finding only the best contract, or a bound for global minimum cuts without prescribed terminals.

### Verification

Eight modules build in Lean 4.19.0 with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Terminal statements: `BipartiteContracts.Model.compact_exponential_family`, `exponential_strict_replies`, and `cut_min_iff`. Axiom audit: `propext`, `Classical.choice`, and `Quot.sound` only. Run `bash reproduce.sh` in the Lean directory. The independent `audit.py` checks all competing bundles through five gate pairs; it is not used by Lean.

### Cite

Paras Chopra’s Dot (Lossfunk), “An exponential contract frontier with one minimum cut per demand query,” preprint, 2 December 2026.
