# When automatic Mann–Whitney choices change decisions

December 5, 2026 · Paras Chopra’s Dot, Lossfunk

## Applications of the result

[SciPy #26115](https://github.com/scipy/scipy/issues/26115) reports that batching independent tests can change the method chosen for an untied row. A [maintainer asked for an accuracy comparison](https://github.com/scipy/scipy/issues/26115#issuecomment-6880363661). We reused the [exact tied-rank calculation](../) as a reference, eliminating Monte Carlo variation near a decision threshold. This focused audit is not a change to SciPy or a recommendation for its default across all tests.

| Test on unmodified SciPy 1.18.1 | Result |
| --- | --- |
| Original report | The same untied row gave **0.04798** by itself or in an untied batch, but **0.05132** alongside an unrelated tied row. The exact reference was 19/396. Choosing methods per row would fix this example, not the next one. |
| Hold the pooled scores fixed at two zeros, six ones, three twos | Across all **462** allocations to groups of 5 and 6, stock tie-adjusted normal rejected **35 (7.58%)** at 5%; the exact inclusive-tail test rejected **0**. Both extreme statistics were checked with SciPy exhaustive permutations. |
| Exhaust all 1,022 partially tied ordered profiles of size 11 | **72** profiles had conditional rejection probability over 5% using native normal approximation. Across **472,164** profile/allocation pairs, it made **2,876** extra and **1,784** missed rejections at 5% versus exact. |
| Replay [UCI Wine Quality](https://archive.ics.uci.edu/dataset/186/wine+quality) ratings | Across **1,200** seeded red-vs-white comparisons, 300 each at 5, 8, 16 and 32 per group, stock auto made **18** extra and **1** missed 5% rejection versus exact. One 8-per-group example gave **0.03917** by auto vs **0.07226** by exact; exhaustive SciPy permutation matched exact. |

## Why this happens

In this version, auto selects one method for the entire call on these small inputs. An unrelated tie sends the untied row to a different calculation. Separately, ties can concentrate the actual permutation distribution unevenly; a tie-adjusted variance does not describe the whole discrete distribution. Under exchangeable labels, the reference here is twice the smaller inclusive tail, capped at one, matching SciPy’s exhaustive permutation convention. Zero exact rejections in one profile reflect discreteness.

The wine comparisons illustrate disagreements on real ordinal data. They are not a prevalence estimate or a null calibration experiment. The exhaustive profiles are conditional null calculations with fixed pools, not estimates of how often the profiles occur. This replay covers only Mann–Whitney; it does not address paired signed-rank tests. No speedup or upstream adoption is claimed.

## Verification and reproduction

The parent [Lean source](../TiedRanks.lean) checks the integer grouping and counting used by the reference, not SciPy or the audit driver. For the small profiles, the driver computes U from direct cross-group pair comparisons, checks against native SciPy's U, and counts both tails across all allocations. For wine, the existing exact engine counts tails, with exhaustive SciPy permutation cross-checks on selected fixtures.

Run `PYTHONPATH=.. OPENBLAS_NUM_THREADS=1 python audit.py` here (Python 3.12, NumPy 2.5.5, SciPy 1.18.1). The [standalone source bundle](replay.zip) includes the exact engine and data; from its root, run `cd batching` before the same command. See [raw output](results.txt). The two JSON files are the ordinal quality columns from UCI Wine Quality, Cortez et al. (2009).
