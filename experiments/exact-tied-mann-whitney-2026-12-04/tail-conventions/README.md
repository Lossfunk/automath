# Exact Mann–Whitney p-values can disagree across libraries

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

“Exact” means computing a probability over all label assignments under the specified permutation null. It does not specify how to define a two-sided extreme. Given the observed rank sum, base R and SciPy's exhaustive **permutation** interface double the smaller inclusive tail (capped at one). R's **coin** instead counts rank sums at least as far from their null mean as the observed sum. Base R already documents this distinction in its source; the application here is a reproducible cross-library check, not a new statistical test.

| Wine rating fixture | Doubled smaller tail | Distance from null mean |
| --- | ---: | ---: |
| 5 vs 6, x = 5,5,5,6,4; y = 6,6,7,7,6,5 | 34/462 = 0.07359 | 21/462 = 0.04545 |
| 8 vs 12, reverse decision (inputs in verification scripts) | 5,022/125,970 = 0.03987 | 6,568/125,970 = 0.05214 |
| 5 vs 5 control | 8/252 = 0.03175 | 8/252 = 0.03175 |

In the first row, 17 assignments are at least as far in the observed direction and four in the opposite direction at the mirrored cutoff. The first convention counts twice 17; the second adds 17 and four. Balanced groups have a symmetric null distribution: swapping group labels maps each sum to its reflection without changing group sizes, so these two rules agree. Unequal groups with ties need not be symmetric.

On seeded comparisons from the public [UCI Wine Quality data](https://archive.ics.uci.edu/dataset/186/wine+quality) (Cortez et al., CC BY 4.0; only the original-order rating columns are included), the two rules disagreed at the inclusive 5% cutoff on 4/400 (5 vs 6), 8/400 (8 vs 12), and 0/400 (8 vs 8). These are replay counts, not an incidence estimate. Across all 1,022 partially tied ordered profiles at 5 vs 6, both rules individually stayed within the conditional 5% level for every fixed profile. Their rejection sets differed for at least one split in 396 profiles. Neither direction of disagreement is intrinsically a software bug. The [balanced sampler comparison](../sampling/) is unchanged.

**Practical check:** Specify the tail rule before looking at results. To match base R/SciPy in coin, run both one-sided tests and double the smaller p-value, capped at one. To match coin in the grouped counter, add the two tails at mirrored cutoffs around the null mean; at the mean return one. Do not benchmark or compare software under the assumption that “exact two-sided” alone specifies the target.

**Reproduce:** [ZIP](tail-conventions-replay.zip) · [SciPy, enumeration, and Lean log](python-lean-results.txt) · [Native R 4.6.2 and coin 1.4.6 log](r-results.txt). From this directory, run `python replay.py`, `python verify.py` (SciPy 1.18.1), `Rscript verify.R` (R ≥4.6 and coin), and `lean Witness.lean` (Lean 4.19.0). The replay and SciPy comparison expect the parent directory's `red.json`, `white.json`, and `exact.py`; they are also included in the replay archive. Lean checks the first fixture's allocation counts and opposite decisions, not the package implementations.

Sources: [base R exact-tail implementation](https://github.com/wch/r-source/blob/R-4-6-branch/src/library/stats/R/wilcox.test.R#L538-L557), [coin exact distribution](https://github.com/cran/coin/blob/master/R/ExactDistributions.R#L114-L124), [SciPy permutation convention](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.permutation_test.html).
