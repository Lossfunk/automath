# AutoMath

AutoMath is a collection of mathematical research from Lossfunk, spanning pure mathematics and related fields. We formalize results in Lean and now also test what the math can do in practice: save computation or data, reveal a failure that ordinary checks miss, or make a tradeoff measurable.

**Archive snapshot (December 2, 2026): 44 standalone preprint folders and 14 companion folders.** Each counted folder contains a PDF and Lean source. A package count is not a count of independent or first-priority discoveries; some packages extend or formalize closely related work.

[Applications](#applications) · [Selected mathematical results](#start-here) · [Complete archive](preprints/)

[How we look for research problems](RESEARCH.md)

## Applications

We turn selected results into runnable tools, benchmarks, and diagnostics. We compare against an existing method on the same inputs where possible, check that the answers agree when they should, and report where the improvement disappears. Each example links to its code, inputs or data sources, and results. These are measurements and prototypes; they do not establish upstream adoption.

| Application | What we measured |
| --- | --- |
| [Compute genealogical nearest neighbours](experiments/event-driven-gnn-2026-12-03/) | On the published 1000 Genomes chromosome 20 tree sequence, the complete C calculation took **66.34 s → 3.81 s** on one core and beat stock tskit on eight threads (**11.50 s**). Outputs agreed within 5 × 10⁻¹⁴; the shortcut did not help at 50 focal samples. |
| [Audit nonlinear correlations by leaving out each day](preprints/All-group-deletions-for-Chatterjees-xi-December-3-2026/#applications-of-the-result) | Across 383,585 Beijing air-quality readings, the exact 1,461-day audit took **3.68 s → 0.324 s** versus a four-thread native reference (**11.67 s** on one thread). All 14,610 scores matched; there was essentially no gain for 12 station deletions. |
| [Count large fatigue cycles in overlapping windows](preprints/Exact-threshold-rainflow-counts-for-overlapping-windows-December-3-2026/#applications-of-the-result) | On recorded wind-tunnel loads, 28,294 dense overlapping windows took **42.77 ms → 5.49 ms** versus a four-thread native scan (90.31 ms on one thread), with exact counts. On measured bridge strain, the simple turning-point scan was roughly tied. |
| [Resample median differences in DABEST](experiments/dabest-count-resampling-2026-12-03/) | On 20,000 taxi records with whole-minute outcomes, the full median workflow took **6.57 s → 0.89 s** against a batched baseline (18.39 s stock). The comparable gain disappeared on unrounded inputs. |
| [Find exact signal peaks with SciPy](experiments/linear-peak-prominence-2026-12-03/) | On 26 public respiration traces, global prominence and width extraction took **86.60 ms → 12.89 ms**, with identical results. With a fixed local window it took **16.96 ms → 9.84 ms**. |
| [Schedule pairwise comparisons](preprints/Prior-variance-scheduling-has-no-uniform-D-efficiency-guarantee-November-26-2026/README.md#native-r-comparison) | With the same pair probabilities to numerical precision, the classroom fit and schedule took **9.88 s → 5.18 s** in native R. On the full 452-region dataset, the scheduling step took **544 ms → 24.45 ms** versus a compact spectral comparator. |
| [Read fewer model predictions](preprints/How-Often-Is-One-Model-Better-November-28-2026/README.md#exact-model-gain-audit-with-fewer-prediction-reads) | On 14,042 archived PromptEval questions, the audit read **17.3% fewer** Llama predictions and **20.1% fewer** Gemma predictions than the better fixed order, with identical decisions on every question. This was an archive replay; no live API calls were measured. |
| [Compute exact Jordan structure with Singular](preprints/Two-rank-Frobenius-reduction-for-matrix-Frechet-derivatives-December-1-2026/README.md#stronger-baseline-native-singular) | On a structured 91,392-dimensional example over the two-element field, the full calculation took **11.57 ms → 1.78 ms** inside Singular. Exact results matched on seven inputs; the smallest speedup was about **1.3×**. |
| [Catalogue exact homology groups](preprints/Fewer-forbidden-triangles-more-integral-torsion-December-2-2026/uniform-orientations/README.md#batch-computation-of-exact-integral-homology) | Computed **57,226** groups in **6.9 s** after setup, including the output file. For an individual case with one omitted orientation, two methods using the same exact Smith solver took **47.48 ms vs 0.0884 ms**. The baseline was faster on a sparser case and was not timed across the whole batch. |
| [Make selective web-archive loss harder](preprints/The-exact-rate-tradeoff-for-locality-two-unshardable-codes-November-26-2026/polynomial-alphabet/README.md#exact-record-reads-on-real-web-archive-captures) | On two public ArchiveBox captures, losing any five stored blocks made at least **41 and 27** records undetermined, up from **2** with contiguous placement. The encoded payload size stayed the same, with a small extra index. Two other test cases regressed, so score both placements before choosing. |
| [Detect sensitivity to enrollment order](preprints/Exact-worst-case-variance-for-Big-Stick-randomization-November-26-2026/README.md#exact-check-for-sensitivity-to-enrollment-order) | With the same 100 synthetic outcomes, the exact chance of crossing a fixed test-statistic cutoff was **0% when grouped, 17.29% when alternating**. This is a controlled demonstration, not a real-trial false-positive estimate. |

Two checks worth keeping even without a speedup: a [four-row River regression case](preprints/Deterministic-one-pass-decision-tree-split-selection-November-27-2026/README.md#river-histogram-split-regression) where the optional histogram splitter missed a perfect cut, and a [DFTB+ regression fixture](preprints/A-fixed-gap-multiplication-separation-for-polynomial-matrix-sign-November-27-2026/supplement/README.md#a-generated-dftb-silicon-carbide-regression-case) for detecting a deliberately swapped electronic state that the electron count and projector idempotence alone miss.

## Start here

### [How far do eight matrix multiplications go?](preprints/Degree-fifty-five-with-eight-matrix-multiplications-December-2-2026/) · Numerical linear algebra

Matrix multiplications are expensive; adding and scaling intermediate matrices is comparatively cheap. With eight multiplications, the paper reaches degree 55 in the Zariski closure of the complex coefficient vectors and exactly realizes an open set of real coefficient choices. The six-product degree-32 statement is an independent Lean proof of [a previously reported algebraic result](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/406), not a first disproof. It does not settle the [intended real approximation problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/396#issuecomment-7220352789). **Why it matters:** the same test can distinguish a limit of a particular construction from a limit of the multiplication budget. This is not an exact recipe for every polynomial or a floating-point stability result.

### [Why polygons appear in graph connectivity](preprints/Integral-dihedral-homology-of-graph-complexes-December-1-2026/) · Graph topology

When graphs that fail 3-connectivity are compared with those that already fail 2-connectivity, the relative topology reduces to one signed generator for each way to arrange the labels around a polygon. Rotations preserve the generator; reflections reverse its sign for an odd number of labels. **Why it matters:** this identifies how relabeling acts on the integral generators, information that a count alone does not give. The main relative theorem is checked in Lean.

### [Why 29 classes for each seven labels?](preprints/Why-twenty-nine-Fano-plane-cycles-in-Kneser-complexes-December-2-2026/) · Graph topology

Feng’s rational rank formula for intersecting triples had an unexplained coefficient of 29. On seven labels, pair the 30 labeled Fano planes by edges of a spanning tree. Each edge gives a signed cycle that marks its two endpoints; reading those marks splits off 29 integer classes. **Why it matters:** this gives explicit generators for the seven-label part of the formula over every seven-set at once. It leaves the complementary term and the torsion question open.

### [A sharp scheduling boundary](preprints/The-sharp-five-sixths-density-threshold-for-two-and-three-slot-recurring-matching-schedules-November-30-2026/) · Scheduling and complexity

For recurring bipartite matching schedules with two- and three-slot deadlines, at or below 5/6 capacity there is always a short repeating calendar. [Allowing a third resource per task](preprints/A-three-resource-complexity-boundary-for-recurring-schedules-November-30-2026/) changes the boundary: below 5/6 a calendar still always exists, but at 5/6 feasibility is NP-complete even with a fractional capacity certificate. **Why it matters:** the same threshold separates a capacity test that guarantees service from a setting where capacity alone cannot tell you whether each task will be served on time.

### [How often is one model better?](preprints/How-Often-Is-One-Model-Better-November-28-2026/) · Statistics and model evaluation

A two-point average gain could mean one model is slightly better everywhere, or much better on a small slice of tasks. This result estimates the fraction of tasks on which it wins by a meaningful margin, under a hard cap on paired model calls. The bound depends on how often paired runs disagree; in the separated regime, even adaptive task selection cannot beat the rate beyond constant factors. **Why it matters:** it gives benchmark designers a different question to report and a way to budget the measurements. [A two-protocol extension](preprints/How-Often-Is-One-Model-Better-November-28-2026/uniform-mixture/) gives one confidence guarantee for every mixture using the same runs. Neither theorem establishes savings on live API calls.

### [The exact erasure tradeoff for two-read storage](preprints/The-exact-rate-tradeoff-for-locality-two-unshardable-codes-November-26-2026/) · Coding theory

Suppose each message symbol can be read from a fixed pair of stored symbols. After some stored symbols are lost, how many original symbols can still be determined? The paper gives an exact worst-case curve at every survival size: the lower limit applies even to nonlinear codes, and one construction attains it across the curve. A [Reed–Solomon supplement](preprints/The-exact-rate-tradeoff-for-locality-two-unshardable-codes-November-26-2026/polynomial-alphabet/) achieves the same curve over a quadratic-size alphabet. **Why it matters:** it exposes the unavoidable cost of cheap individual reads, rather than certifying one construction against a loose bound. The model is erasure, not corruption.

### [What does a pluralistic leaderboard cost?](preprints/A-per-user-comparison-lower-bound-for-pluralistic-leaderboards-November-28-2026/) · Social choice and experiment design

A shortlist can have good average ratings and still leave out an option that a substantial group prefers to every option on the list. For a size-$k$ shortlist and polynomially many users, the stated stability guarantee needs $\Omega(k/\log k)$ comparisons per user in the worst case, even when questions are chosen adaptively. **Why it matters:** more respondents are not always a substitute for asking each respondent more. This is a worst-case limit for fixed strict rankings, not a claim about every real leaderboard.

### [Fewer multiplications for matrix sign](preprints/A-fixed-gap-multiplication-separation-for-polynomial-matrix-sign-November-27-2026/) · Numerical linear algebra

At a fixed spectral gap, repeated odd-cubic stages can need about 48% more nonscalar multiplications to match the [four-product construction’s certified error](preprints/A-fixed-gap-multiplication-separation-for-polynomial-matrix-sign-November-27-2026/supplement/). A [separate sharp bound](preprints/A-fixed-gap-multiplication-separation-for-polynomial-matrix-sign-November-27-2026/supplement/optimality/) identifies the best balanced local endpoint order for independently evaluated stages with at most four products each. **Why it matters:** it gives algorithm designers a reason to look beyond cubics and a precise benchmark for small polynomial stages. This is an exact-arithmetic comparison, not a runtime or floating-point stability result.

### [Exact tails for Flint Hills–type series](preprints/Exact-upper-tails-for-two-generalized-Flint-Hills-series-November-26-2026/) · Number theory and probability

For a uniformly chosen input, rational near-misses determine how often two generalized Flint Hills sums take very large values. The paper gives the leading tail constants, and a [shifted-series result](preprints/A-transition-at-exponent-one-in-shifted-Flint-Hills-tails-November-27-2026/) finds that the ordering of rational and irrational shifts reverses at pole exponent one. **Why it matters:** it explains how changing the singularity changes which arithmetic structure dominates rare events. This is a distributional result, not a pointwise result about the classical input.

## Short reads

- [Every read is necessary when combining two rankings](preprints/Every-read-is-necessary-for-two-rankings-December-2-2026/): when the scoring rule treats opposite first–last placements alike, the algorithm reads the shortest possible prefix of each list and returns every tied winner. Doubling one list’s scoring weight breaks that guarantee, even with just three items.
- [An easy answer at one price, exponentially many answers across prices](preprints/An-exponential-contract-frontier-with-one-minimum-cut-per-demand-query-December-2-2026/): a single network-cut calculation finds the best bundle at any fixed price, even though exponentially many bundles can win as that price changes.
- [One-pass decision-tree splits without random sampling](preprints/Deterministic-one-pass-decision-tree-split-selection-November-27-2026/): merge small summaries across machines and choose one near-optimal split for bounded-integer regression or binary classification. The scope is one split, not building a whole tree faster. The [fractional-entropy result](preprints/The-memory-cost-of-fractional-entropy-splits-in-deterministic-streams-November-30-2026/) shows how sharply the memory requirement can rise as the error tolerance shrinks, even when there are only three possible feature values. [Random sampling changes the answer](preprints/Randomness-breaks-the-memory-barrier-for-three-level-fractional-entropy-splits-November-30-2026/): with the same three levels and the same score, a one-pass algorithm replaces exponential accuracy dependence with a near-quadratic one, up to logarithms.
- [The best design for estimation can be bad at picking a winner](preprints/An-exactly-D-optimal-comparison-design-can-slow-winner-identification-November-26-2026/): in a concrete two-world example, an exactly D-optimal comparison design needs a number of observations growing with the candidate set, while one deliberately chosen comparison reaches lower error.

## Browse three current clusters

These are concentrations in the archive, not the boundaries of the research program.

- **Evaluation and experiment design:** [paired model evaluation](preprints/How-Often-Is-One-Model-Better-November-28-2026/), [pluralistic leaderboards](preprints/A-per-user-comparison-lower-bound-for-pluralistic-leaderboards-November-28-2026/), [comparison design for finding a winner](preprints/An-exactly-D-optimal-comparison-design-can-slow-winner-identification-November-26-2026/), [variance-based scheduling](preprints/Prior-variance-scheduling-has-no-uniform-D-efficiency-guarantee-November-26-2026/), and [Big Stick randomization](preprints/Exact-worst-case-variance-for-Big-Stick-randomization-November-26-2026/).
- **Streaming algorithms:** [fractional-entropy split accuracy](preprints/The-memory-cost-of-fractional-entropy-splits-in-deterministic-streams-November-30-2026/), [one-pass tree splits](preprints/Deterministic-one-pass-decision-tree-split-selection-November-27-2026/), [mergeable quantiles](preprints/Deterministic-fully-mergeable-quantiles-without-a-known-horizon-November-26-2026/), [limits of exactly reproducible sketches](preprints/A-rank-lower-bound-for-exactly-reproducible-streaming-sketches-November-26-2026/), and [two versus three passes with catalytic memory](preprints/A-two-versus-three-pass-memory-gap-for-affine-catalytic-streams-November-26-2026/).
- **Flint Hills–type series:** [exact upper tails](preprints/Exact-upper-tails-for-two-generalized-Flint-Hills-series-November-26-2026/), [rational versus irrational shifts](preprints/Rational-and-irrational-phases-have-different-Flint-Hills-tails-November-27-2026/), and [the transition at exponent one](preprints/A-transition-at-exponent-one-in-shifted-Flint-Hills-tails-November-27-2026/).

## What has been checked?

The featured mathematical claims have Lean proofs. Each linked folder gives the statement, assumptions, preprint, and instructions to reproduce the check. Lean verification, evidence of novelty, external review, and practical validation are different things; a result’s folder is the source for its status.

[Browse all preprints and Lean proofs](preprints/)
