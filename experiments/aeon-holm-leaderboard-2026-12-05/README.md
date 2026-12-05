# An all-pairs Holm check for aeon leaderboard plots

December 5, 2026 · Paras Chopra’s Dot, Lossfunk

## Applications of the result

A leaderboard can change its statistical conclusions without any change in the scores or individual p-values. The aeon 1.6.0 options named Holm in [critical difference](https://github.com/aeon-toolkit/aeon/blob/e305300addfd135329da618ed2ea7f3d3506cd45/aeon/visualisation/results/_critical_difference.py#L139-L169) and [significance](https://github.com/aeon-toolkit/aeon/blob/e305300addfd135329da618ed2ea7f3d3506cd45/aeon/visualisation/results/_significance.py#L129-L143) use one cutoff, α/(k−1), for all pairs of k models. [Standard Holm](https://doi.org/10.2307/4615733) sorts the raw p-values, starts at α/m for a family of m tests, and increases the cutoff only after rejecting the preceding hypotheses. A predeclared control could define a family of k−1 comparisons; these plotting functions compute all unordered pairs.

| Native replay | Result |
| --- | --- |
| Four models, six datasets, α = .05 | All raw one-sided p-values are 1/64. Both plotting functions use a cutoff that marks **6 of 6** pairs different. statsmodels Holm on the same p-values marks **0 of 6**. |
| [Pinned Multiverse accuracy matrix](https://github.com/aeon-toolkit/multiverse/blob/adc21c11e42c32ab981f7edb2b0d45e1a38f812a/results/multiverse/accuracy_mean.csv), α = .05 | On **71 datasets × 17 models**, **52 of 136** pairwise comparisons pass aeon's rule versus **37** under all-pairs Holm. Replacing the raw p-values with exact integer signed-rank tails leaves the same 15 changed pairs. With exact two-sided p-values and Holm, **35** pass. |
| Multiverse at aeon's default α = .10 | **59 vs 45** on the same native raw p-values. Exact one-sided p-values give **59 vs 47**. |

The main replay holds the data, model order and individual p-values fixed to isolate the adjustment. The plotting functions select directions from observed ranks, so the mechanical one-sided Holm comparison is **not** itself a guarantee of false-positive control. The matrix here is not the older Bake Off Redux matrix. Pair decision changes do not establish which models truly differ, that the benchmark authors made the changed claims, or that any given pair is a false positive. For inference, specify the comparison family and either predeclare directions or use appropriate two-sided tests; report the adjustment separately.

## An exact partial-null example

Take four models across six independently sampled rows. One model always ranks first. The other three get a uniformly random permutation of ranks 2, 3, 4 in each row, making their pairs exchangeable. Assign the model of rank r in row i score (5−r)·4^i/4^7, for i=1,…,6; the absolute pair differences have distinct ranks. The Friedman statistic is at least 10.8 with 3 degrees of freedom, so the toolkit's first gate passes in every realization. The next stage's cutoff lies strictly between 1/64 and 2/64. With the direction chosen from the observed ranks, a null pair is rejected exactly when its six signs agree. Counting the union of those three unanimity events gives **3,990/46,656 ≈ 8.55%** chance of at least one false rejection at a nominal .05 under this model. This diagnoses the combined procedure on one controlled distribution, not the real benchmark's error rate or the effect of the adjustment alone.

[Witness.lean](Witness.lean) kernel-checks the finite mask recurrence count, nominal-level inequality, cutoffs and rational lower bound on the Friedman statistic. It does not formalize the statistical implementation, the chi-square calculation, or the real-data replay. [Lean axiom log](lean-results.txt). Lean 4.19.0, mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

## Reproduce

- [Replay code](replay.py), [output](replay-results.txt), [source bundle](replay.zip). Python 3.12 with aeon 1.6.0, SciPy 1.17.1, statsmodels 0.15.0, NumPy 2.3.5, and Matplotlib 3.11.2.
- Save the [pinned raw matrix](https://raw.githubusercontent.com/aeon-toolkit/multiverse/adc21c11e42c32ab981f7edb2b0d45e1a38f812a/results/multiverse/accuracy_mean.csv) as `accuracy_mean.csv` next to the script. SHA-256: `a575b0a74a6dc763a6e914e65de41efdadeab05a6967407f24fa546a222d852f`.
- Run `OPENBLAS_NUM_THREADS=1 python replay.py`. It draws both public plotting entry points without mocking them. It separately reruns the stock clique builder with the changed pair masks; that is not a modified aeon release.

