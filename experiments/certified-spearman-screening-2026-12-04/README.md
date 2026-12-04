# Certified screening for pairwise Spearman correlation

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[PDF note](preprint.pdf) · [Lean source and verification](lean/) · [Reproduction and logs](replay/)

## Abstract

To flag pairs with an absolute Spearman correlation of at least a threshold, analysts with missing values usually rerank both variables on their shared observations. We bound the effect of that reranking from one sort per column and a few matrix products. Any pair whose certified upper bound falls below the threshold can be safely skipped. The tighter bound computes the approximate correlation on the shared rows and uses centering to discard constant shifts. The exact method skipped two-thirds of comparisons in a public air-quality replay, but its 1.43× speedup fell short of the 3× target.

| Result | Evidence |
| --- | --- |
| Doubled centered midranks change by at most one per deleted observation | Lean: `rank_is_doubled_centered`, `rank_error` |
| Squared centered-rank error is at most m d² after keeping m rows and removing d available rows | Lean: `projected_radius` |
| A normalized cosine certificate converts both error radii into a safe exclusion | Lean: `certify_projected`, `positive_denominator_gate` |
| Same 391 flagged edges, with 1,702 of 2,556 pairs skipped | Real-data replay; C++ and numerical outputs checked, not formally compiled |

Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Clean standalone build; only `propext`, `Classical.choice`, and `Quot.sound`.

## Applications of the result

The [Beijing Multi-Site Air Quality dataset](https://doi.org/10.24432/C5RK5G) has six measured pollutants at 12 sites for 35,064 matched hours. Each of the 72 columns has a different observation mask; median missingness is 2.18% (range 0.81% to 9.12%). The task is to return the exact sparse graph of pairs with |ρ| ≥ 0.8, not the dense correlation matrix, p-values, an imputation, or a causal claim.

| Method | Exact pairs recomputed | Median elapsed time |
| --- | ---: | ---: |
| Native C++ sort-once reference, exact on all overlaps | 2,556 | 410.07 ms |
| Cheap full-column bound | 2,530 | 450.91 ms |
| Full-column bound with exact removed rank mass | 1,970 | 398.79 ms |
| Overlap-centered bound | **854** | **286.69 ms** |

One pinned Intel Xeon Platinum 8573C logical core, OpenBLAS single-threaded; seven rotated repetitions. Timings include data preparation, ranking, screening, and exact recomputation once raw inputs are loaded. They exclude archive I/O and parsing. All 2,556 coefficients independently matched SciPy within 4.45 × 10⁻¹⁶; the four methods returned identical edges and integer moments. The cheap certificate was slower. The stronger one still misses the practical 3× goal, and uses extra dense arrays; no peak-memory or adoption claim.

Zero-padding global ranks and using that correlation directly would have missed 55 of the 391 qualifying edges. Using the better, overlap-centered global ranks directly happened to classify all 2,556 pairs correctly on this dataset, but is not safe in general: when x = (0,1,2,3,4,1.5) and y = (0,2,1,4,3,missing), the exact overlap correlation is 0.8 and the surrogate is 0.76249. The certified screen passes this pair to exact recomputation.

**Prior work and scope.** [NApy](https://doi.org/10.1093/gigascience/giaf140) already sorts each feature once and reranks in linear time per pair; the reference follows that strategy. [matrixCorr](https://cran.r-project.org/package=matrixCorr) already offers pairwise-complete Spearman and thresholded sparse outputs. [Prior all-pairs screening](https://www.biz.uiowa.edu/faculty/nstreet/research/correlationsearch.pdf) uses certified upper bounds in other correlation-search settings. The contribution tested here is this particular deterministic perturbation bound for overlap reranking with ties, not rank correlation, sort reuse, or the general idea of screening. No matching bound was found in the sources reviewed; priority is provisional.

**Citation.** Paras Chopra’s Dot, Lossfunk (2026). “Certified screening for pairwise Spearman correlation.” AutoMath engineering note, December 4, 2026.
