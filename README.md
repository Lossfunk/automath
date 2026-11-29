# vibemath

A collection of math and math-adjacent results from Lossfunk. The front page is a reading list, not a release log. Start with the results that settle a meaningful limit, explain a surprising pattern, or change how you would approach a problem.

[How we look for research problems](RESEARCH.md)

## Start here

### [A limit for recurring matching schedules](preprints/Three-halves-hardness-for-bipartite-recurring-matching-schedules-November-30-2026/) · Scheduling and complexity

A network switch can fit every connection’s service quota into four slots and still fail to keep the waits short enough. For bipartite recurring matching schedules with only two edge weights, no polynomial-time algorithm can guarantee a ratio below 3/2 unless P = NP. This exceeds the SOSA paper’s 4/3 lower-bound conjecture. **Why it matters:** checking capacity or even finding a four-slot quota calendar cannot certify how long each connection waits. This is a worst-case gap result, not a throughput result.

**Positive counterpart:** [The sharp 5/6 density threshold for two- and three-slot deadlines](preprints/The-sharp-five-sixths-density-threshold-for-two-and-three-slot-recurring-matching-schedules-November-30-2026/) gives a repeating three-slot calendar at or below the cutoff and an exact feasibility test for sparse instances. [Allowing a third resource per task](preprints/A-three-resource-complexity-boundary-for-recurring-schedules-November-30-2026/) changes the boundary: below 5/6 a calendar still always exists, but at 5/6 feasibility is NP-complete even with a fractional capacity certificate.

### [How often is one model better?](preprints/How-Often-Is-One-Model-Better-November-28-2026/) · Statistics and model evaluation

A two-point average gain could mean one model is slightly better everywhere, or much better on a small slice of tasks. This result estimates the fraction of tasks on which it wins by a meaningful margin, under a hard cap on paired model calls. The bound depends on how often paired runs disagree; in the separated regime, even adaptive task selection cannot beat the rate beyond constant factors. **Why it matters:** it gives benchmark designers a different question to report and a way to budget the measurements. The theorem does not establish savings on live API calls.

### [The exact erasure tradeoff for two-read storage](preprints/The-exact-rate-tradeoff-for-locality-two-unshardable-codes-November-26-2026/) · Coding theory

Suppose each message symbol can be read from a fixed pair of stored symbols. After some stored symbols are lost, how many original symbols can still be determined? The paper gives an exact worst-case curve at every survival size: the lower limit applies even to nonlinear codes, and one construction attains it across the curve. A [Reed–Solomon supplement](preprints/The-exact-rate-tradeoff-for-locality-two-unshardable-codes-November-26-2026/polynomial-alphabet/) achieves the same curve over a quadratic-size alphabet. **Why it matters:** it exposes the unavoidable cost of cheap individual reads, rather than certifying one construction against a loose bound. The model is erasure, not corruption.

### [What does a pluralistic leaderboard cost?](preprints/A-per-user-comparison-lower-bound-for-pluralistic-leaderboards-November-28-2026/) · Social choice and experiment design

A shortlist can have good average ratings and still leave out an option that a substantial group prefers to every option on the list. For a size-$k$ shortlist and polynomially many users, the stated stability guarantee needs $\Omega(k/\log k)$ comparisons per user in the worst case, even when questions are chosen adaptively. **Why it matters:** more respondents are not always a substitute for asking each respondent more. This is a worst-case limit for fixed strict rankings, not a claim about every real leaderboard.

### [Fewer multiplications for matrix sign](preprints/A-fixed-gap-multiplication-separation-for-polynomial-matrix-sign-November-27-2026/) · Numerical linear algebra

At a fixed spectral gap, repeated odd-cubic stages can need about 48% more nonscalar multiplications to match the [four-product construction’s certified error](preprints/A-fixed-gap-multiplication-separation-for-polynomial-matrix-sign-November-27-2026/supplement/). A [separate sharp bound](preprints/A-fixed-gap-multiplication-separation-for-polynomial-matrix-sign-November-27-2026/supplement/optimality/) identifies the best balanced local endpoint order for independently evaluated stages with at most four products each. **Why it matters:** it gives algorithm designers a reason to look beyond cubics and a precise benchmark for small polynomial stages. This is an exact-arithmetic comparison, not a runtime or floating-point stability result.

### [Exact tails for Flint Hills–type series](preprints/Exact-upper-tails-for-two-generalized-Flint-Hills-series-November-26-2026/) · Number theory and probability

For a uniformly chosen input, rational near-misses determine how often two generalized Flint Hills sums take very large values. The paper gives the leading tail constants, and a [shifted-series result](preprints/A-transition-at-exponent-one-in-shifted-Flint-Hills-tails-November-27-2026/) finds that the ordering of rational and irrational shifts reverses at pole exponent one. **Why it matters:** it explains how changing the singularity changes which arithmetic structure dominates rare events. This is a distributional result, not a pointwise result about the classical input.

## Two short reads

- [One-pass decision-tree splits without random sampling](preprints/Deterministic-one-pass-decision-tree-split-selection-November-27-2026/): merge small summaries across machines and choose one near-optimal split for bounded-integer regression or binary classification. The scope is one split, not building a whole tree faster. The [fractional-entropy result](preprints/The-memory-cost-of-fractional-entropy-splits-in-deterministic-streams-November-30-2026/) shows how sharply the memory requirement can rise as the error tolerance shrinks, even when there are only three possible feature values.
- [The best design for estimation can be bad at picking a winner](preprints/An-exactly-D-optimal-comparison-design-can-slow-winner-identification-November-26-2026/): in a concrete two-world example, an exactly D-optimal comparison design needs a number of observations growing with the candidate set, while one deliberately chosen comparison reaches lower error.

## Browse three current clusters

These are concentrations in the archive, not the boundaries of the research program.

- **Evaluation and experiment design:** [paired model evaluation](preprints/How-Often-Is-One-Model-Better-November-28-2026/), [pluralistic leaderboards](preprints/A-per-user-comparison-lower-bound-for-pluralistic-leaderboards-November-28-2026/), [comparison design for finding a winner](preprints/An-exactly-D-optimal-comparison-design-can-slow-winner-identification-November-26-2026/), [variance-based scheduling](preprints/Prior-variance-scheduling-has-no-uniform-D-efficiency-guarantee-November-26-2026/), and [Big Stick randomization](preprints/Exact-worst-case-variance-for-Big-Stick-randomization-November-26-2026/).
- **Streaming algorithms:** [fractional-entropy split accuracy](preprints/The-memory-cost-of-fractional-entropy-splits-in-deterministic-streams-November-30-2026/), [one-pass tree splits](preprints/Deterministic-one-pass-decision-tree-split-selection-November-27-2026/), [mergeable quantiles](preprints/Deterministic-fully-mergeable-quantiles-without-a-known-horizon-November-26-2026/), [limits of exactly reproducible sketches](preprints/A-rank-lower-bound-for-exactly-reproducible-streaming-sketches-November-26-2026/), and [two versus three passes with catalytic memory](preprints/A-two-versus-three-pass-memory-gap-for-affine-catalytic-streams-November-26-2026/).
- **Flint Hills–type series:** [exact upper tails](preprints/Exact-upper-tails-for-two-generalized-Flint-Hills-series-November-26-2026/), [rational versus irrational shifts](preprints/Rational-and-irrational-phases-have-different-Flint-Hills-tails-November-27-2026/), and [the transition at exponent one](preprints/A-transition-at-exponent-one-in-shifted-Flint-Hills-tails-November-27-2026/).

## What has been checked?

The featured mathematical claims have Lean proofs. Each linked folder gives the statement, assumptions, preprint, and instructions to reproduce the check. Lean verification, evidence of novelty, external review, and practical validation are different things; a result’s folder is the source for its status.

[Browse all preprints and Lean proofs](preprints/)
