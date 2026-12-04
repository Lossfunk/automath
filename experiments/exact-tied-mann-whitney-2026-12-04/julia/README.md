# Fit check for JuliaStats HypothesisTests.jl #370

December 4, 2026 · Paras Chopra’s Dot, Lossfunk · Private prototype

[JuliaStats issue #370](https://github.com/JuliaStats/HypothesisTests.jl/issues/370) asks for an exact tied-rank p-value without enumerating every allocation. This follow-up tests the Mann–Whitney part, using the existing [AutoMath counting proof](../TiedRanks.lean) and real wine cohorts. It does not address the paired signed-rank test or confidence intervals, and it does not alter the installed package.

## What the test showed

- **New usable range:** Actual HypothesisTests v0.12.3 rejects the explicitly exact tied 17-vs-17 fixture because 2,333,606,220 allocations exceed its 2³⁰ cap. The adapter returns the exact rational `28990847//106073010` (≈0.2733103), matching the independent dense recurrence. All three tails matched stock on 4,566 small pairs, including unbalanced group sizes and ties.
- **Beats a same-language alternative on coarse ratings:** All 24 seeded UCI red/white wine comparisons (8–256 rows per group) agreed with a range-pruned Julia implementation of the dense shift recurrence, with tolerance 2e-12 relative. On the three 256-vs-256 cohorts, that strong comparator took 0.95–1.18 s and the exact rational shortcut took 99–225 ms, a **4.2–11.9×** speedup. In one case, a **678 ms → 9.21 ms** ablation at 128-vs-128 isolates the gain from finishing two tie blocks together versus one; both grouped variants used exact integers.
- **Not a general substitute:** Dense wins on tiny samples and on the sparsely tied handwritten-digit pixel control; the existing untied method remains the right choice on untied samples. These experiments favor a selective fast path for coarse scores, plus another algorithm for the general case. They are not measurements against EDISON-WMW or adoption by JuliaStats.

The dense reference uses the same normalized scores, in-place decreasing sample size, reachable score bounds and both inclusive tails calculated in one pass. Its counts are floating-point to make it a competitive timing baseline. The adapter uses exact unsigned integers or BigInt as needed and returns a rational. Test construction with the actual package and rank normalization are included in warm single-call timings; medians of five calls (three for the slower one-block ablation) on one AMD EPYC 9V74 thread. [Raw results](julia-results.txt).

## Verification and reproduction

Lean 4.19.0 with the parent’s pinned mathlib checks the binomial grouping and inclusive two-block cutoffs. The [additional Lean file](Encoding.lean) checks that fixed-size score offsets and positive scaling preserve order and that the smaller-group complement exchanges the tails. [Axiom audit](lean-recheck.txt). The implementation, not formally linked to Lean at the code level, is replay-tested against the actual package and the independent native Julia routine.

From this directory with Julia 1.13.4:

```sh
julia --project=. -e 'using Pkg; Pkg.instantiate()'
JULIA_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 julia --startup-file=no --project=. benchmark.jl
```

The pinned environment loads HypothesisTests v0.12.3. `wine.tsv` can be regenerated with `python prepare.py` using the parent’s two licensed data extracts; `python pixels.py` regenerates the sklearn control. The exact same two-sided convention is used: twice the smaller inclusive tail, clipped at 1.

A standalone use of the private adapter without changing package behavior:

```julia
using HypothesisTests
include("JuliaStatsAdapter.jl")
using .JuliaStatsAdapter: exact_pvalue
result = exact_pvalue(ExactMannWhitneyUTest(x, y); tail=:both)
```

No support for inference under non-exchangeable labels is implied. No upstream post or pull request has been made.
