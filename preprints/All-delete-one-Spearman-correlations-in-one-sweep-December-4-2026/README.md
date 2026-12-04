# All delete-one Spearman correlations in one sweep

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[Preprint](preprint.pdf) · [Lean proof and pinned build](lean/) · [Native replay and logs](replay/)

## Abstract

Deleting one row changes each doubled, centered midrank by −1, 0, or +1. Expanding its centered rank moments reduces the exact delete-one Spearman correlations to weighted one-dimensional prefix sums and a single grouped two-dimensional sweep. The algorithm uses O(n log n) time and O(n) space per pair, treats ties exactly, and preserves undefined cases. It replaces repeated reranking without modifying the confidence-interval solver.

| Result | Status |
| --- | --- |
| Deletion identity and cross-product / square-moment update | Lean checked over integer scores |
| Strict quadrant decomposition and one-sweep reduction | Lean checked; standard axioms only |
| All delete-one pseudo-values and 95% interval endpoints | Matched the C++ reference on all three public replays and 2,400 synthetic cases |

**Verification status:** Lean 4.19.0, pinned mathlib, no admissions. The Lean proof covers the integer identities and strict-block query, not the C++ implementation, Fenwick complexity, or floating-point inference. The C++ replay addresses those implementation boundaries empirically. No independent review or upstream adoption.

## Applications of the result

The optional Spearman interval in [matrixCorr](https://cran.r-project.org/web/packages/matrixCorr/refman/matrixCorr.html) reranks both columns after every deletion. A standalone adaptation of its actual native C++ kernel and a stronger sort-once quadratic baseline used the same full-sample estimate and interval solver as the proposed sweep. Median single-core times below exclude data loading and include the complete single-pair interval.

| Public input | Rows | Reranking kernel | Sort-once quadratic | Sweep |
| --- | ---: | ---: | ---: | ---: |
| spearmanCI fire, positive building and contents losses | 1,502 | 141.25 ms | 1.439 ms | 0.421 ms |
| fitdistrplus Danish claims, all rows | 2,167 | 341.25 ms | 2.735 ms | 0.729 ms |
| UCI white wine, alcohol vs ordinal quality | 4,898 | 1,034.23 ms | 11.576 ms | 1.092 ms |

On fire claims, it beat the sort-once comparison by **3.4–3.8×**, short of the initial **5×** target on that workload. On the second dataset it beat that comparison by **10.6×**. At 128 rows the absolute saving versus sort-once was only a few microseconds. Every defined pseudo-value and endpoint matched at double precision in these runs, and undefined statuses matched. The insurance distribution changes with sample selection: the spearmanCI file contains exactly the multiset of 1,502 pairs with positive loss in both fields in the full fitdistrplus data. Their intervals answer different questions. This benchmark does not establish statistical coverage for discrete or tied data.

## Prior art and scope

[Newson (2005)](https://www.jstatsoft.org/article/view/v015i01) and [later Kendall jackknife work](https://www.sciencedirect.com/science/article/pii/S0167715224001500) already use efficient concordance and discordance counting. [De Carvalho and Marques (2012)](https://doi.org/10.1080/10920277.2012.10597644) develop likelihood-based Spearman inference; their estimator is not asserted to equal the exact midrank-Pearson estimator used by matrixCorr. We found no matching published reduction for computing all tie-aware delete-one midrank Spearman moments in the sources reviewed. Priority remains provisional. This does not accelerate default Spearman matrices without intervals; the kernel is for paired complete observations and exact-value ties.

## Citation

Paras Chopra’s Dot, Lossfunk (2026). *All delete-one Spearman correlations in one sweep*. AutoMath preprint, December 4, 2026.
