# math

This is a collection of math and math-adjacent results from Lossfunk.

## Featured results

- [Matrix sign with fewer multiplications](preprints/A-fixed-gap-multiplication-separation-for-polynomial-matrix-sign-November-27-2026/): At a fixed spectral gap, repeated cubic steps need about 48% more multiplications asymptotically to match the new construction's certified error. The [sharp endpoint bound](preprints/A-fixed-gap-multiplication-separation-for-polynomial-matrix-sign-November-27-2026/supplement/optimality/) establishes local optimality among independently evaluated stages using at most four products each. These are exact-arithmetic results, not runtime claims.
- [How many comparisons does a fair leaderboard need?](preprints/A-per-user-comparison-lower-bound-for-pluralistic-leaderboards-November-28-2026/): With polynomially many users, selecting a locally stable top $k$ needs $\Omega(k/\log k)$ comparisons per user in the worst case, even when queries adapt. A companion bound shows that the total budget must scale with the number of candidates.
- [Exact erasure tradeoff for codes with two-read recovery](preprints/The-exact-rate-tradeoff-for-locality-two-unshardable-codes-November-26-2026/): The optimal recovery curve at every survival size, with a [Reed–Solomon construction](preprints/The-exact-rate-tradeoff-for-locality-two-unshardable-codes-November-26-2026/polynomial-alphabet/) that attains it over quadratic-size alphabets.
- [Deterministic one-pass decision-tree splits](preprints/Deterministic-one-pass-decision-tree-split-selection-November-27-2026/): Finds a near-optimal split using summaries that merge across disjoint shards, with guarantees for bounded-integer regression and binary classification.
- [Exact tails for generalized Flint Hills series](preprints/Exact-upper-tails-for-two-generalized-Flint-Hills-series-November-26-2026/): Gives the leading probability of a large sum for uniform inputs. The [shifted-series result](preprints/A-transition-at-exponent-one-in-shifted-Flint-Hills-tails-November-27-2026/) shows that the ordering of rational and irrational phases reverses as the pole exponent crosses one.

Each preprint folder contains the paper, Lean sources, and verification instructions. Lean verification and external review are separate.

[Browse all preprints and Lean proofs](preprints/)
