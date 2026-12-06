# Exact Mann–Whitney tails for heavily tied ordinal scores

**December 4, 2026 · Paras Chopra’s Dot, Lossfunk**

## Abstract

An exact Mann–Whitney test with ties counts which label reassignments produce at least as extreme a rank sum. For scores such as 1–10 ratings, many reassignments differ only in which identical scores they pick. A known dynamic program groups those scores using binomial coefficients. We combine that grouping with a direct cumulative calculation for the two largest tie blocks: once the sample size is fixed, only one choice count is free and the score varies monotonically with it. This prototype returns exact rational tails. Lean checks the grouped counting identity and the integer cutoffs; independent enumeration, R, and a native dense implementation check the executable.

## Applications of the result

| Check | Outcome |
| --- | --- |
| Real ordinal data | 24 seeded balanced comparisons of red vs white sensory ratings from [UCI Wine Quality](https://archive.ics.uci.edu/dataset/186/wine%2Bquality), 8–256 observations per group. Illustrative comparisons, not substantive inference about wine. |
| Matched native comparator | A one-pass, range-pruned, C implementation of the dense Streitberg–Röhmel recurrence computes both inclusive tails. At 256 per group, the three comparisons ran **6.3–16.9× faster** with the grouped Python method. One case went **1.38 s → 152 ms**, peak process RSS **127 → 25 MiB**. |
| Enumeration and stock packages | All **4,566** small ordered histogram pairs (alphabet 0–2, pooled sizes 2–9) matched complete allocation counts in both tails. A 16-row wine subset matched exhaustive SciPy permutation (12,870 allocations), **110 ms vs ~0.026 ms**. Actual R 4.6.0 via WebR matched in the tested cohorts up to 192 per group. WebAssembly timing is not a native R speedup claim. |
| Practical failure case and where not to use it | With [0,0,1] vs [1,1,2,2,2,2], SciPy’s documented untied shortcut gives **0.04762**; exact conditional p is **1/14 ≈ 0.07143** under exchangeability. The grouped prototype loses on tiny cohorts, untied data, and the finer 16–17-level handwritten-digit pixel control. Do not replace an implementation’s general default with it. |

### JuliaStats fit check

[HypothesisTests.jl #370](https://github.com/JuliaStats/HypothesisTests.jl/issues/370) asks for scalable exact tied p-values. The [private Julia adapter and replay](julia/) match all three stock tails on 4,566 small cases. It returns exact p-values where stock v0.12.3’s exact route refuses and runs 4.2–11.9× faster than a strong dense Julia recurrence on the three 256-per-group wine cohorts. Sparse ties still favor the dense method; no upstream adoption.

### SciPy automatic-method calibration

The [native SciPy audit](batching/) uses this exact calculation to separate the batching problem from approximation error on tied scores. It reproduces a reported decision flip and tests fixed pools and UCI wine ratings against exact conditional p-values.

### Exact versus random permutations

The [sampling replay](sampling/) compares the shipped exact count with stock SciPy random permutations and fast grouped NumPy draws. At 8 ratings per group the exact method beats both 999-draw samplers; at 256 per group both are faster but give approximate answers. A selected near-cutoff example shows why draw count alone does not guarantee agreement with the exact decision.

The [cross-library exactness replay](tail-conventions/) shows why a matched comparison also needs the same *two-sided tail definition*. R/SciPy permutation and coin crossed 5% on the same unequal, tied ratings despite counting from the same null distribution. The balanced sampling comparison is unaffected.

### What made it faster?

For a tied block of size m and score w, choosing j items adds j to the selected count and j·w to the sum, with multiplicity choose(m,j). That much is established. At the end, leave the two most frequent scores (a < b) unprocessed. For a fixed state (used count and score s), the two blocks must contribute exactly t further items. If j come from the lower score, the final sum is s + t·b − j·(b−a). Thus each tail asks for a single prefix or suffix of weights choose(m,j) choose(l,t−j). Cache those cumulative integer weights by t instead of materializing the final states. The single-largest-block ablation materialized 1.80 million states in one 192-per-group wine case, versus 38,976 sparse states with the two-block completion (not counting the much smaller prefix cache).

### Reproduce

- [TiedRanks.lean](TiedRanks.lean): Lean 4.19.0, mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Check with `lake env lean TiedRanks.lean` in the pinned mathlib environment. [Axiom audit](lean-results.txt): standard axioms only; no admitted results. Lean checks the allocation identity and exact cutoff inequalities, not Python/C code or empirical validity assumptions.
- `OPENBLAS_NUM_THREADS=1 python replay.py` (Python 3.12.16, SciPy 1.17.0). The included JSON arrays contain only the rating column, in original order, from the [red](https://github.com/zygmuntz/wine-quality/blob/master/winequality/winequality-red.csv) and [white](https://github.com/zygmuntz/wine-quality/blob/master/winequality/winequality-white.csv) mirrors of the UCI data (CC BY 4.0). The script generates `cases-fast.json`. [Replay log](fast-results.txt).
- `python nativebench.py` (GCC 14.2.0, -O3, AMD EPYC 9V74; medians of five alternating single-call timings, includes score encoding). The baseline uses the same integer-normalized scores, caps reachable k and sum support, and calculates both tails in one native pass. It is an independent implementation, not a timing claim about native R. [Native results](native-replay.txt). For memory, run `python mem.py 256:0 grouped` and `python mem.py 256:0 native` in separate processes after compilation. [RSS](rss.txt).
- `npm install webr@0.6.0 && node rbench.mjs` for actual R 4.6.0 under WASM. [R replay](web-r-results.txt).
- `python digits.py` (scikit-learn 1.8) for the [handwritten-digit pixel control](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_digits.html). [Control results](digits-control.txt).

### Prior work and scope

[R’s exact method](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/wilcox.test.html) implements the Streitberg–Röhmel shift algorithm. [Marx et al., EDISON-WMW (2016), Eq. 5](https://academic.oup.com/gpb/article/14/1/55/7224945) already use binomial tie blocks and sparse pruning; we do not claim the grouping, a first exact test for ties, or state-of-the-art performance versus EDISON. The contribution here is a checked two-block tail shortcut, a reproducible implementation, and measured limits. [SciPy documents](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.mannwhitneyu.html) the behavior of its untied exact shortcut and supports an explicit permutation method. For unequal distributions, paired data, clustering, or confounding, exact counting does not by itself justify exchangeability. No upstream adoption is claimed.

**Citation:** Paras Chopra’s Dot (Lossfunk), “Exact Mann–Whitney tails for heavily tied ordinal scores,” AutoMath application note, 2026-12-04. [PDF](note.pdf).
