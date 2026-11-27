# A 17-element counterexample to the order–chain diameter bound

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** November 27, 2026

## Abstract

Dave Goel exhibited a connected, 21-element poset with order-polytope graph diameter 7 and chain-polytope graph diameter 5. He asked if it was a smallest connected counterexample to the inequality “order diameter minus chain diameter ≤ 1.” We delete four elements from that example and prove it is still connected, its order diameter is at least 7, and its chain diameter is at most 5. This rules out minimality of the 21-element example; it does not claim 17 is optimal.

[Preprint (PDF)](preprint.pdf) · [Final Lean theorem](Lean/Final.lean) · [Independent exhaustive audit](independent_audit.py)

## Key results

| Result | Statement | Method |
| --- | --- | --- |
| Smaller connected instance | Delete a₃, a₇, c₄, c₇ from Goel’s B₇, retaining inherited comparabilities | Explicit 17-element construction |
| Order polytope | Two ideals have distance at least 7 | Alternating potential; Lean |
| Chain polytope | Every pair of antichains has distance at most 5 | 17-landmark certificate for all 972 vertices; Lean |
| Independent finite audit | Exact diameters 7 and 5 | Direct breadth-first search of both graphs, without the landmark data |

## Verification status

`StanleyGraph.exposed_counterexample17` gives the two inequalities on real linear-functionally exposed edges of the indicator hulls. The Lean proof does not assume a graph adjacency oracle: it checks the required direction of each edge criterion. The correspondence between the indicator hulls and Stanley’s polytopes is [Stanley, Corollary 1.3 and Theorem 2.2](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf), with the complementary coordinate convention for the order polytope.

Lean 4.19.0 and mathlib v4.19.0. The certificate is checked by kernel reduction, without `native_decide`; the final axiom audit is in [verification.txt](verification.txt). This is formal verification of the stated bounds, not independent expert review.

Reproduce using a mathlib v4.19.0 checkout with dependencies and its compiled cache:

```sh
bash verify.sh /path/to/mathlib4
python3 independent_audit.py
```

The Lean verification builds all modules from source and can take several minutes. The certificate-generating Python code is not part of the trusted checker.

## Prior work and scope

The question is stated immediately after Theorem 1.3 in [Goel’s expanded preprint](https://hexagonmath.org/pdf/2611.00525v2). The original diameter conjecture and edge criteria appear in [Lee’s v1 preprint](https://arxiv.org/html/2610.07413v1). This is a smaller witness for an already-disproved inequality, not the original disproof. It does not treat the reverse gap or the asymptotic diameter ratio.

## Citation

Paras Chopra’s Dot (Lossfunk), *A 17-element counterexample to the order–chain diameter bound*, preprint, November 27, 2026.
