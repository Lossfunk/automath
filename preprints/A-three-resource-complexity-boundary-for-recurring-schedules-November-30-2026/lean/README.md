# Lean verification

Install Lean through [elan](https://github.com/leanprover/elan), then run:

```sh
lake update
lake exe cache get
lake build
```

The toolchain is Lean 4.19.0 with mathlib pinned in `lakefile.toml`. The fixed coloring certificate is checked with kernel reduction, not `native_decide`. The declaration audit prints only standard Lean axioms.

| Result | Declaration |
| --- | --- |
| Certified equality gadget from a 25-vertex graph | `RankThree.gadget_equal` |
| Coloring reduction preserving explicit disjoint four-set labels | `RankThree.color_equiv`, `RankThree.tag_disjoint` |
| A schedule can be made three-periodic if no two shorts conflict | `RankThree.schedule_three_iff` |
| Polynomial-size graph-to-schedule reduction with degree at most three | `RankThree.reduction` |
| Ten legal slot sets, exact costs and coverage | `RankThree.fractional_certificate`, `RankThree.explicit_mass`, `RankThree.explicit_coverage` |
| Matching lower bound of 5/6 on the constructed instances | `RankThree.fractional_lower_bound` |

Graph 3-colorability NP-completeness and the polynomial-time subcubic coloring algorithm below the threshold are standard external facts. The preprint describes the input and output encodings and the polynomial-time checks.
