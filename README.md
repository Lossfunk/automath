# AutoMath

**Proofs that make real work cheaper or more reliable.**

AutoMath is a collection of Lean-verified mathematics and reproducible applications from Lossfunk. We look for ideas that transfer between problems, then check whether they save computation, memory, or measurements, or make a failure visible. The pure math stands on its own; a practical claim requires separate evidence.

Check out [the writeup on this experiment here](https://letters.lossfunk.com/p/i-asked-my-ai-to-prove-two-theorems).

**Archive snapshot (December 4, 2026): 56 top-level preprint folders, plus companions.** A folder is not a count of independent or first-priority discoveries.

[Applications catalogue](APPLICATIONS.md) · [Research chronology](CHRONOLOGY.md) · [Selected mathematical results](#start-here) · [Complete archive](preprints/)

[How we look for research problems](RESEARCH.md)

## How we find opportunities

A good library can be fast in general and still do unnecessary work on a particular workload. Its default has to handle many inputs, so it may not know that consecutive queries share nearly all their data, or that a batch of candidates cannot affect the answer. Specialized paths also have a cost: setup, memory, and code to maintain. Some opportunities aren't speedups at all. A routine can return a plausible result while violating a property its ordinary tests don't check, as in our [NetworkX sampling replay](experiments/exact-spanning-tree-counts-2026-12-04/sampling/).

1. **Start with a real bottleneck.** Search across domains for reported slowdowns, costly workarounds, and reproducible wrong answers in widely used workflows. Check the current release and the best existing workaround before investing.
2. **Look for a mathematical reason.** Can we reuse overlapping work, rule out candidates, or identify something that must stay the same under a change like rescaling? Write down the savings or reliability gain we expect, and what would disprove it.
3. **Prove first, then measure.** Check the key guarantee in Lean, then replay realistic inputs against the strongest baseline with the same answer or guarantee. Count setup and end-to-end cost, include cases where the shortcut should lose, and report time, memory, or errors separately. Keep negative results. Prefer ideas that pay off in more than one workflow.

## Applications

These replays test what the proofs buy in practice. A cheaper audit or a reproducible failure can be as useful as a speedup.

| Featured application | What changed |
| --- | --- |
| [Numerical linear algebra: keep the condition check](experiments/lapack-banded-condition-frontier-2026-12-07/) | A condition-checked smoother on 108,000 recorded samples went **5.65 s → 23.5 ms**, with a bitwise-identical estimate and fitted curve. Tested Reference-LAPACK patch candidate, not an upstream release. |
| [Image processing: exact rolling-ball background](preprints/Exact-integer-rolling-ball-backgrounds-from-tangent-certificates-December-4-2026/short-axis/) | On the reported scikit-image input, geometry clipping alone took **293 → 43.8 s**; adding the contrast bound reached **1.51 s** and cut peak RSS **224 → 44 MiB**, with identical output. A separate exact native scan went **1.53 s → 67 ms** with the contrast rule. |
| [Signal processing: exact peak properties in NeuroKit2](experiments/neurokit2-exact-peak-properties-2026-12-04/) | On the full SciPy ECG, **3.65 s → 7.86 ms** versus stock, with the same outputs; **2.74 s → 3.41 ms** on a PhysioNet segment. Most of the gain came from simple NumPy changes. |
| [Databases: exact rolling distinct counts](preprints/Exact-rolling-distinct-counts-with-peer-exclusion-December-4-2026/) | On 3.48 million rows, **3.284 → 0.704 s** versus the ordinary distinct window plus correction and **1,234 → 391 MiB** peak RSS in a separate matched check. [PostgreSQL compatibility](preprints/Exact-rolling-distinct-counts-with-peer-exclusion-December-4-2026/postgresql/) was verified, not timed. |
| [Maps: locate GPS points along a known route](experiments/indexed-distance-along-known-route-2026-12-04/) | The Seattle GPS replay took **44.96 → 0.827 ms** versus a matched native scan, including setup, or **342.58 → 17.56 ms** using Shapely alone. All **44,326** Seattle and MBTA results matched stock bit for bit. |
| [Transport: audit the effects of cancellations](preprints/All-single-trip-cancellations-in-one-sparse-timetable-scan-December-4-2026/) | Weekday scan **22×** faster than native compact batching. [Counting reachable jobs](preprints/All-single-trip-cancellations-in-one-sparse-timetable-scan-December-4-2026/job-access/) instead of stops changed which cancellation looked most consequential, while also exposing departure-grid sensitivity. |
| [Statistics: exact leave-one-out rank correlation](preprints/All-delete-one-Spearman-correlations-in-one-sweep-December-4-2026/) | Same intervals, **3.8×** faster on Danish fire claims and **10.6×** on UCI wine versus a native sort-once baseline. |
| [Evaluation: make an exact decision with fewer reads](preprints/How-Often-Is-One-Model-Better-November-28-2026/README.md#exact-model-gain-audit-with-fewer-prediction-reads) | **17–20% fewer archived prediction reads** on 14,042 PromptEval questions, with identical decisions. Not a live API cost claim. |
| [Design: draw the same comparison schedule with less state](preprints/Prior-variance-scheduling-has-no-uniform-D-efficiency-guarantee-November-26-2026/README.md#draw-pairs-without-building-the-table) | 700 cold draws: **1.22 MB → 9.3 KB** retained state and **1.33 → 0.12 ms**; when the full table was already warm it won. |
| [Software correctness: catch a missed perfect split](preprints/Deterministic-one-pass-decision-tree-split-selection-November-27-2026/README.md#river-histogram-split-regression) | Four rows expose a missed split in River’s optional histogram splitter. The value is a reproducible correctness test, not a claimed library speedup. |

**[See all applications, their resource folders, and the negative controls →](APPLICATIONS.md)**

### Recent reliability and speed checks

- **[Databases: reuse a distinct count across a threshold grid](experiments/exact-distinct-counts-across-thresholds-2026-12-06/).** On 3.48 million taxi trips, a 64-filter DuckDB query went **1.80 s → 0.20 s** and **547 → 182 MiB** peak RSS versus the stronger native control, with every result unchanged.
- **[Model evaluation: check how a leaderboard calls a winner](experiments/aeon-holm-leaderboard-2026-12-05/).** On 17 models across 71 datasets, aeon’s plotting rule flagged **52** pairs as different; standard Holm flagged **37**, with the same individual p-values. Lean checks a finite example where aeon’s combined procedure exceeds its nominal error rate.
- **[Statistics: know when exact beats sampling](experiments/exact-tied-mann-whitney-2026-12-04/sampling/).** With 8 tied ratings per group, exact counting took **0.015 ms vs 0.078 ms** for an optimized 999-draw sampler; with 256 per group, the sampler won (**0.50 vs 101 ms**). [Matching the definition of a two-sided tail](experiments/exact-tied-mann-whitney-2026-12-04/tail-conventions/) also matters: two exact libraries can otherwise reach opposite decisions.
- **[Data analysis: keep rolling correlations unchanged when units change](experiments/polars-rolling-correlation-invariance-2026-12-06/).** Stock Polars produced a correlation of **−1.414** after an exact offset on a three-row fixture. On a separate, deliberately rescaled Seattle weather stress test, normalizing inputs recovered all **1,432** defined correlations. This is a tested workaround, not an upstream patch or a claim about ordinary-scale data.


## Start here

### [Can a scheduler use partial forecasts without becoming brittle?](preprints/A-smooth-scheduler-with-partial-processing-time-forecasts-December-8-2026/) · Scheduling

When estimates cover a random half of the jobs, a rank-based schedule guarantees at most **1.5× the offline optimum** if those estimates are right. A fixed error coefficient still applies when they are wrong, regardless of the number of jobs. This answers the [smoothness question in Benomar and Perchet (ICML 2024, §6.1)](https://arxiv.org/html/2405.01013#S6.SS1) in the single-machine, simultaneous-batch model. **Why it matters:** each forecast can inform when to trust the others. The guarantee is Lean-verified. A [two-archive replay](experiments/rank-scheduling-trace-replay-2026-12-08/) did not clear the practical-gain threshold. A [second proof](preprints/The-sharp-asymptotic-guarantee-for-scheduling-with-partial-exact-predictions-December-8-2026/) gives a different scheduler for **exact** forecasts and matches the published asymptotic lower bound: about **1.4571×** the optimum when half the job lengths are known. [Ranks alone](preprints/Optimal-partial-predictions-for-scheduling-need-only-give-the-order-December-8-2026/) now attain that same factor without any numeric forecasts, provided the sampled ranks are correct. A [fourth proof](preprints/Sharp-scheduling-with-noisy-partial-rankings-December-8-2026/) handles ranks that are wrong: it keeps the same sharp guarantee at zero error and bounds the added cost by how far apart the misordered jobs are.

### [How much advice does a cache actually need?](preprints/Sharp-bounds-for-paging-with-randomly-missing-forecasts-December-8-2026/) · Online algorithms

A cache can match the best possible worst-case tradeoff even when exact next-use hints arrive only on a random fraction of requests, with no option to ask for more. With constant hint coverage, the guarantee no longer gets worse as the cache grows. Matching upper and lower bounds are Lean-checked in the passive-hint model; this is not an observed hit-rate gain. The [tolerant extension](preprints/Paging-with-missing-and-inaccurate-forecasts-December-8-2026/) proves that wrong forecasts add a penalty proportional to the number of large errors, not their magnitude. The same rule falls back to a logarithmic worst-case bound if the forecasts are useless. A [held-out replay](experiments/sparse-forecast-caching-heldout-2026-12-08/) showed no practical gain: the tested rule lost to tuned frequency/recency on all three workloads, even with exact hints at 10% coverage.

### [When is the trace of a huge matrix cheap to recover?](preprints/Sharp-deterministic-trace-estimation-for-binary-matrices-December-8-2026/) · Numerical linear algebra

Under a recursive block symmetry, a matrix with \(2^q\) rows needs exactly \(q+1\) real product-query responses to recover its trace. Lean checks the parity cancellation and the matching deterministic lower bound, even for adaptive procedures on positive definite inputs. At 1,024 rows the exact replay used 11 responses. The theorem is about exact oracle calls, not elapsed time; the unrestricted randomized problem remains open.

A [companion theorem](preprints/Exact-recovery-of-hidden-diagonal-plus-low-rank-matrices-December-8-2026/) uses a coding-theory sketch to recover the **entire** hidden matrix in \(2r+1\) product calls when it is an unknown diagonal plus rank \(r\). The finite-field replay used five calls at dimension 4,096, with every entry matching. This is an exact query guarantee, not a timing or stability claim.

[Precision changes that picture](preprints/Precision-costs-for-rank-one-product-query-trace-estimation-December-8-2026/): even rank one can require far more than exponentially many product queries in the number of factors when each full reply may have a fixed normwise error. Lean checks matching leading bounds for the rank-one model. This is not a floating-point failure report.

[Two calls suffice under a different error guarantee](preprints/Two-product-probes-under-response-relative-error-December-8-2026/): if the error scales with the exact reply rather than the matrix norm, sample a coordinate based on the first reply and use the second call to calibrate scale. This works for arbitrary rank-one directions and was checked on an exact compressed stress fixture, not a deployed solver.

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
