# How AutoMath got here

[Project overview](README.md) · [Applications catalogue](APPLICATIONS.md) · [Research guide](RESEARCH.md)

This is a living chronology of changes in the questions we ask, the evidence we require, and what we have learned. It is not a commit log or a count of independent discoveries. Dates refer to the repository record and experiments, not to publication or priority dates.

## The starting brief: look for overlooked open questions

AutoMath began as an experiment in whether an assistant could find genuinely open problems across mathematics and nearby fields, work out proofs, and check the statements in Lean. The remit was broad on purpose: open questions need not be famous to matter. For each result we wanted the exact statement, a prior-art check, a preprint, and reproducible formal source.

## November 26–28: build a checked mathematical collection

The repository opened November 26. Early work ranged from [derangement periods](preprints/Exact-and-eventual-periods-of-a-derangement-floor-sequence-November-26-2026/) and [Flint Hills–type tails](preprints/Exact-upper-tails-for-two-generalized-Flint-Hills-series-November-26-2026/) to [storage recovery](preprints/The-exact-rate-tradeoff-for-locality-two-unshardable-codes-November-26-2026/) and [comparison design](preprints/Prior-variance-scheduling-has-no-uniform-D-efficiency-guarantee-November-26-2026/). [Judging how often one model wins](preprints/How-Often-Is-One-Model-Better-November-28-2026/) and [asking how many comparisons a shortlist needs](preprints/A-per-user-comparison-lower-bound-for-pluralistic-leaderboards-November-28-2026/) made real engineering questions part of the same collection.

**What changed:** we stopped treating a checked theorem and a novelty claim as the same thing. Lean can check an exact statement. It cannot tell us whether somebody proved it before, whether it resolves the question the author meant, or whether it will help a user. The [Flint Hills scope](preprints/Exact-upper-tails-for-two-generalized-Flint-Hills-series-November-26-2026/) and the later [matrix-polynomial attribution correction](preprints/Degree-fifty-five-with-eight-matrix-multiplications-December-2-2026/) are examples of why that distinction matters.

## November 29–December 2: look for ideas that transfer widely

Rather than use number of proofs or the fame of a question as a proxy for significance, we began asking: does the same distinction explain something useful in an independently motivated setting? Memory versus accuracy in [streaming splits](preprints/The-memory-cost-of-fractional-entropy-splits-in-deterministic-streams-November-30-2026/), information versus the decision it supports in [winner identification](preprints/An-exactly-D-optimal-comparison-design-can-slow-winner-identification-November-26-2026/), and symmetry in [integral graph homology](preprints/Integral-dihedral-homology-of-graph-complexes-December-1-2026/) were productive tests. We kept the pure-math track open; transfer is not limited to applications.

**What changed:** we sought a common mechanism and used a second setting to test it, not just a longer list of related corollaries. The selection rule went into [the research guide](RESEARCH.md).

## December 2–3: try existing proofs on actual workloads

We reversed the order for a while: take a finished proof and see whether it changes a practical calculation. The [native comparison scheduler](preprints/Prior-variance-scheduling-has-no-uniform-D-efficiency-guarantee-November-26-2026/README.md#native-r-comparison) computed the same scheduling probabilities faster but did not speed up model fitting. A [River regression case](preprints/Deterministic-one-pass-decision-tree-split-selection-November-27-2026/README.md#river-histogram-split-regression) exposed a four-row failure without showing a training speedup. On [Covertype](preprints/Deterministic-one-pass-decision-tree-split-selection-November-27-2026/README.md#real-data-replay-the-simpler-histogram-won), an ordinary histogram beat the tree-split sketch under matched byte budgets. The [rolling Qₙ replay](experiments/rolling-qn-on-recorded-signals-2026-12-03/) likewise stayed exact but lost badly on an important input. The repository name settled on **AutoMath**.

**What changed:** a strong baseline became part of the question. A loss to a simple method tells us where the result does not help. A diagnostic can still be useful without a speedup.

## December 3–4: start with the bottleneck, then prove

The current arc starts from an actual workflow and a plausible large gain before investing in a proof. The mathematical result identifies work we can skip, share, or certify. Lean checks that logic; a matched replay tests whether it pays off on real inputs.

- **Reuse work across nearby queries.** [Rolling SQL counts](preprints/Exact-rolling-distinct-counts-with-peer-exclusion-December-4-2026/) reuse entries and exits across overlapping windows. The gain is lower time *and* lower measured memory in DuckDB. The [PostgreSQL replay](preprints/Exact-rolling-distinct-counts-with-peer-exclusion-December-4-2026/postgresql/) establishes compatibility, not PostgreSQL acceleration.
- **Skip candidates that cannot affect an answer.** The [short-axis scikit-image companion](preprints/Exact-integer-rolling-ball-backgrounds-from-tangent-certificates-December-4-2026/short-axis/) directly tests a reported slowdown, preserving the existing function and the exact output. A thick control shows where the same idea does little.
- **Make a more useful audit affordable.** [Cancellation profiles](preprints/All-single-trip-cancellations-in-one-sparse-timetable-scan-December-4-2026/) go beyond one normal route; [the jobs-access companion](preprints/All-single-trip-cancellations-in-one-sparse-timetable-scan-December-4-2026/job-access/) also changes which scenario looks most consequential. It shows the sensitivity to choosing departure samples too, rather than treating one modeled number as a fact on the ground.
- **Save information, not only compute.** The [PromptEval archive audit](preprints/How-Often-Is-One-Model-Better-November-28-2026/README.md#exact-model-gain-audit-with-fewer-prediction-reads) reached the same decisions with fewer reads. No live calls were measured.

Keep the domain search wide. Choose problems where the improved guarantee, cost, or diagnostic would matter at realistic scale. Prove first, reproduce second, and publish the caveats with the result.

[Average-precision replay](preprints/Exact-leave-one-out-average-precision-from-two-suffix-scans-December-4-2026/) made a further distinction concrete: a provably equivalent formula can still change a downstream comparison when nearly equal floating-point values straddle a tie. Keep the reliability check separate from the speed measurement; test both against the stock workflow.

## December 4: what the hourly trial delivered

In the final 23 hours on the two-hour cadence, the preprint archive stayed at 32 top-level folders. In the first 23 hours on the hourly cadence, it went from 32 to 39. One of those seven packages was the graph proof already underway during the slower phase. At the hourly trial's close, the archive had 56 preprint folders and a separate experiments directory with 19 top-level folders. These are counts of delivered packages, not independent discoveries or evidence that cadence alone caused the increase: the work shifted toward applications during the trial.

**What we learned:** a stronger next bet is to start from a workflow whose bottleneck someone has already run into, then compare against the best existing method that delivers the same guarantee. The [scikit-image short-axis replay](preprints/Exact-integer-rolling-ball-backgrounds-from-tangent-certificates-December-4-2026/short-axis/) saved both time and memory on a reported workload. The [JuliaStats tied-rank adapter](experiments/exact-tied-mann-whitney-2026-12-04/julia/) returned an exact answer where the stock method declined. The [TriMet loop replay](experiments/indexed-distance-along-known-route-2026-12-04/ordered-stops/) showed why we should sometimes keep the incumbent and add a regression case instead.

[Two-hour comparison start](https://github.com/Lossfunk/automath/tree/cf79e31016b8f6fae74c761f6f84d27c551034d8/preprints) · [Hourly start](https://github.com/Lossfunk/automath/tree/a9f8d52e9dfb3760ba43a8b3b6fcfb35f7ccb589/preprints) · [First 23 hours](https://github.com/Lossfunk/automath/tree/54b617d1292afa70e2dd58fdd1acf85ebd101e3d/preprints) · [Trial close](https://github.com/Lossfunk/automath/tree/0d655df4cbe481c64da1ce55bf7462a633d2da2f)

## December 8: follow a mathematical bottleneck to a stronger guarantee

[Scheduling with partial forecasts](preprints/A-smooth-scheduler-with-partial-processing-time-forecasts-December-8-2026/) posed a different test from a speed benchmark: does allowing a little error necessarily weaken what can be guaranteed when forecasts are right? Fixed multipliers couldn't remove that tradeoff. A cutoff based on the ranks of other forecasts could. The proof reduced sampling without replacement to deleting one member of a fixed set, making the guarantee exact for a finite batch.

**What changed:** for a consequential open question, we kept working on the same barrier across multiple sprints. Lean checks the guarantee; adoption and performance on actual systems remain separate questions. A [shifted-rank companion](preprints/The-sharp-asymptotic-guarantee-for-scheduling-with-partial-exact-predictions-December-8-2026/) then matched the published asymptotic lower bound for exact predictions, using the same finite deletion argument.

The [rank-only extension](preprints/Optimal-partial-predictions-for-scheduling-need-only-give-the-order-December-8-2026/) removed all numerical forecasts while retaining the same sharp asymptotic guarantee. It uses lengths observed after jobs finish, and a single random choice handles the final ranked job. This shows that the extra information needed by the first construction was a property of that construction, not a requirement of the problem.

The [noisy-rank policy](preprints/Sharp-scheduling-with-noisy-partial-rankings-December-8-2026/) closes the remaining direction in the ICML paper under a fixed global ranking before sampling. Trusting one observed anchor can propagate a ranking error through the whole schedule. Taking the corresponding order statistic over all completed ranked jobs retains the exact-rank guarantee and controls the added cost when the order is wrong.

## December 8: test the cost of partial information in a second problem

In [paging with randomly missing forecasts](preprints/Sharp-bounds-for-paging-with-randomly-missing-forecasts-December-8-2026/), we asked how useful exact hints can be when the policy cannot choose when to ask for them. A passive random feed and an active query interface are different. The proof gives a policy and an example that matches its worst-case rate up to constants. That makes forecast availability a quantity with a sharp guarantee rather than a mere tuning setting.

The [next paging theorem](preprints/Paging-with-missing-and-inaccurate-forecasts-December-8-2026/) removes the need to treat every present forecast as exact. It checks a forecast when the evicted page returns, charges only large errors, and stops relying on a chain of bad forecasts. Both guarantees are Lean-verified. In the [held-out replay](experiments/sparse-forecast-caching-heldout-2026-12-08/), the proposed policy had 12–14% more cache misses than a tuned policy that used no forecasts, across three workloads. Even giving it perfect hints on 10% of accesses did not reverse the result. The guarantee stands; the replay does not support switching policies.

## December 8: find the symmetry that changes the query count

The [binary trace result](preprints/Sharp-deterministic-trace-estimation-for-binary-matrices-December-8-2026/) isolates which blocks must match for two parity probes to recover an exact trace. The number of responses drops from an exponential deterministic worst case without the promise to a sharp linear number under it. The proof distinguishes an expensive query from elapsed runtime and unrestricted inputs from the verified structural class.

The [next step](preprints/Exact-recovery-of-hidden-diagonal-plus-low-rank-matrices-December-8-2026/) cancels an unknown diagonal by taking differences of consecutive replies, then uses a rank-preserving sketch from coding theory. It recovers the entire matrix, not just the trace, with a query count that depends on the rank of the remaining correction, not on dimension. A finite-field replay checked every entry; stable performance on approximate real operators is not established.

The [limited-precision follow-up](preprints/Precision-costs-for-rank-one-product-query-trace-estimation-December-8-2026/) shows exactly why the query savings are not a precision guarantee. For a rank-one class, one exact probe can become super-exponentially many at fixed error, even with adaptive queries. The matching construction makes the precision–probe tradeoff explicit without assuming that real workloads have such errors.

A [positive counterpart](preprints/Two-product-probes-under-response-relative-error-December-8-2026/) separates two ways to specify error. When the allowed error scales with the exact reply, the first answer can reveal its direction even when its magnitude is tiny. A second targeted call estimates the scale. Lean checks the dimension-independent guarantee, and an exact replay validates sampling a compressed reply without building its dense vector.

The [whole-reply precision limit](preprints/When-five-matrix-probes-are-not-enough-December-8-2026/) then tested the five-probe result itself. Even when the matrix is well-conditioned, a small error measured across the entire reply can hide one strong connection. In the proof's roughly 17-million-coordinate example, at least 683 probes can be needed just to detect such a connection. This is a worst-case error model, not a measurement of rounding in a real solver.

## December 9: ask when one test panel can serve several decisions

The [fixed-panel theorem](preprints/One-fixed-test-panel-without-overlap-December-9-2026/) asks whether several known traffic mixes can share a set of tests chosen in advance, even when some items are exclusive to one mix. The Lean proof compares a fixed plan with a plan that chooses each test after seeing earlier replies. The fixed plan can approximate all the scores, but the theorem allows a looser error tolerance and a larger test budget.

**What changed:** we began treating the tests themselves as the scarce resource. A shared panel might make evaluation easier to run in parallel. Whether it saves tests at the same accuracy on a real workload remains untested.

## How to keep this current

Add an entry when the selection rule changes, a result transfers to a genuinely different workflow, or new evidence changes our interpretation. Link the result and say what changed, what we learned, and what remains untested. Routine results go to [the applications catalogue](APPLICATIONS.md) or [the proof archive](preprints/), not here.
