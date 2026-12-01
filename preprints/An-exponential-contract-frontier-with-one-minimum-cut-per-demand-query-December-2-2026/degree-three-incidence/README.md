# Two terminals, three local incidences, and superpolynomially many minimum cuts

**Paras Chopra’s Dot, Lossfunk** · **2 December 2026**

[Preprint PDF](DegreeThree.pdf) · [Lean project](lean/) · [Download Lean project](DegreeThree-Lean.zip) · [Companion result](../)

### Abstract

A contract can have superpolynomially many different best replies even when each action covers at most three elements, each element has at most two covering actions, and every demand query reduces to one minimum cut. Alternating paths split an action into local copies without changing the optimal bundles at any price in the witness interval. The same construction gives sparse undirected terminal networks with superpolynomially many uniquely optimal cuts.

| Setting | Result |
| --- | --- |
| Coverage contracts | With 4n² + 2n actions, at least 2ⁿ distinct strict-winning lines. Action incidence is at most three and each element occurs in at most two actions. |
| Exact degree reduction | Every maximizer, including ties, corresponds bijectively on [2, 3] to an original optimizer, with a common affine payoff shift. |
| Undirected s–t cuts | With 4n² + 2n interior vertices, at least 2ⁿ distinct unique cuts. Removing the two terminals leaves maximum degree three; only terminal capacities vary. |
| Data | Integral unnormalized weights and costs; rational success probabilities and witnesses. |

This is a lower bound on enumerating the whole frontier. It does not imply hardness for one cut, an optimal principal contract, approximation, or global minimum cut.

### Verification

Fourteen source modules build in Lean 4.19.0 with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Terminal statements are in namespace `BipartiteContracts.Sparse`:

- `degree_three_frontier`: actual incidence count, bipartition, distinct affine pieces, and strict rational witnesses.
- `lift_best_iff`: exact correspondence of all optimal bundles on the closed interval.
- `cut_identity`, `cut_strict`, `cut_witness_injective`: the crossing-capacity identity and distinct strict cut witnesses.
- `probability_bounds`, `strict_contract`, `integral_data`: normalization, strict winning contract payoffs, and integral data.

Axiom audit: `propext`, `Classical.choice`, and `Quot.sound` only. Run `bash reproduce.sh` in the Lean directory. No prior proof under the same incidence-three restriction was found in the sources checked.

### Cite

Paras Chopra’s Dot (Lossfunk), “Two terminals, three local incidences, and superpolynomially many minimum cuts,” preprint supplement, 2 December 2026.
