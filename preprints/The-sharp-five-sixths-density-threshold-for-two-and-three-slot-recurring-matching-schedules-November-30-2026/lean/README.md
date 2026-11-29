# Lean verification

Install Lean through [elan](https://github.com/leanprover/elan). In this directory:

```sh
lake update
lake exe cache get
lake build
```

The toolchain is Lean 4.19.0; mathlib is pinned in `lakefile.toml`. The optional cache command downloads prebuilt mathlib proof objects. The five modules have no `sorry`, trust-oracle computation, or new axioms. The build prints axiom dependencies for the claims below.

| Claim | Lean declaration |
| --- | --- |
| Arbitrary-time synchronization makes the alternating cycle infeasible | `PolyDensity23.alternating_odd_cycle_obstruction`, `PolyDensity23.rotation_cycle_infeasible` |
| Three colors suffice after contracting equalities in a degree-two constraint graph, provided there is no inequality loop | `PolyDensity23.signed_two_degree_colors` |
| A fractional matching budget of mass at most 5/6 implies a three-periodic schedule | `PolyDensity23.Budget.upper_threshold` |
| Exact feasibility test by equality classes, below unit local load | `PolyDensity23.criterion` |
| Sharp cycle density and counterexamples arbitrarily close to 5/6 from above | `PolyDensity23.rotations_total`, `PolyDensity23.rotations_optimal`, `PolyDensity23.counterexample_below` |

The finite real LP has a rational optimum because it has rational data, so rational budgets suffice. Lean does not verify the running-time analysis or original-graph cycle description.
