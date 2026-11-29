# Lean verification

Install Lean through [elan](https://github.com/leanprover/elan), then run:

```sh
lake update
lake exe cache get
lake build
```

This uses Lean 4.19.0 and the pinned mathlib commit. The modules audit the axioms of the principal claims.

| Claim | Declaration |
| --- | --- |
| Scalar lower and upper slopes for fractional powers | `FractionalSplits.chord_bound` |
| Rare-label tail bound for arbitrary finite split sides | `FractionalSplits.rare_gain_tail` |
| Each label's total split gain is nonnegative | `FractionalSplits.nonnegative_atom` |
| Uniform continuity bound on estimated weighted child scores | `FractionalSplits.leaf_stability` |
| Uniform optimizer regret, including approximate numerical maximization | `FractionalSplits.candidate_regret` |
| Exact cut-score gap and deterministic state injection | `FractionalSplits.exact_loss_gap`, `FractionalSplits.state_injection` |
| Exponential code and memory-state count | `FractionalSplits.exponential_code`, `FractionalSplits.memory_lower` |

The upper proof takes interval estimates as input to the checked regret bound. The q-digest procedure, word-size accounting, and conversion to asymptotic accuracy scales are given in the preprint. The verification does not certify an executable tree learner or a runtime benchmark.
