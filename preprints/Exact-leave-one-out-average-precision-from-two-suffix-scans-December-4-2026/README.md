# Exact leave-one-out average precision from two suffix scans

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[Preprint](preprint.pdf) · [Lean verification](lean/) · [Native replay and logs](replay/)

## Abstract

For scikit-learn's unweighted binary step average precision (AP), every test-row deletion can be scored after one sort per model. A deletion changes its tie block and shifts cumulative counts for the blocks that follow. Each later correction depends only on whether the omitted row was positive or negative. Two suffix sums give every delete-one score in linear work after sorting, including tied scores and the zero-positive convention. The resulting paired diagnostic identifies which single held-out rows can reverse a model comparison.

| Result | Status |
| --- | --- |
| Same tie-group cumulative counts, exact delete-one formula, and two suffix recurrences | Lean checked over rationals |
| Paired model difference and zero remaining positives | Lean checked; independent exact fractions and stock tests |
| Three frozen-score replays, paired BCa endpoints, and a floating-point rank counterexample | Native/Python numerical evidence, not formal coverage or implementation verification |

**Verification status:** Clean Lean 4.19.0 rebuild with pinned mathlib and standard axioms only. C++ arithmetic, SciPy, and the confidence interval are not formally verified.

## Applications of the result

On [CalArena’s TabRepo test predictions](https://huggingface.co/datasets/probkit/CalArena), CatBoost led LightGBM by **0.124 AP percentage points** on the 7,600-row Scania APSFailure fold. Removing any one of **six specific held-out rows** reversed that ranking. On the 8,859-row motion dataset, the examined CatBoost/LightGBM order was unchanged by every single deletion. No fitting is repeated, and these are checks on the frozen predictions only.

Times below include observed-score computation, the jackknife, paired draw generation, bootstrap scoring, and the 95% BCa interval at 999 replicates, after inputs are loaded. The two native paths use exactly the same counts, draws and interval routine, and both sort just once. The native control already caches earlier AP contributions and rescans only subsequent positive-containing blocks.

| Frozen test set / models | Stock SciPy + scikit-learn | Native sort-once control | Native suffix version | Stock-score compatible suffix version |
| --- | ---: | ---: | ---: | ---: |
| Scania, CatBoost vs LightGBM | 22.84 s | 61.27 ms | 61.08 ms | 2.37 s |
| Motion, CatBoost vs LightGBM | 28.75 s | 89.18 ms | 78.69 ms | 2.47 s |
| Scania, RandomForest vs ExtraTrees | 14.66 s | 47.57 ms | 45.79 ms | 1.26 s |

The stock comparison is a single run; native medians use five rotated trials. The many-fold whole-interval advantage over stock includes avoiding repeated sorts for the bootstrap **as well as** the jackknife. The suffix change by itself did **not** meet the 5× overall target versus the strong control. On motion data the already-sorted jackknife stage did go **9.27 → 0.115 ms**, but with 9,999 draws the full interval went only **800 → 777 ms**. No coverage or upstream adoption claim.

**Reliability finding.** On an 11-row tied-score control, mathematically equivalent bootstrap scores differed by at most 4.45 × 10⁻¹⁶, yet SciPy-style bias rank counts changed from **(499, 501)** to **(498, 500)**. The upper endpoint moved from **0.19073 to 0.18985**. Predicates such as “less than or equal” are not stable under small floating-point perturbations at equality. Keeping the exact stock observed score and bootstrap vector avoids this rank discrepancy while the suffix jackknife replaces repeated omitted-row evaluation. We verify byte equality of the preserved bootstrap vector and numerical agreement of stock interval endpoints on the three archived cases. This is a compatibility choice, not a new interval estimator.

## Scope and citation

[Scikit-learn's AP definition](https://scikit-learn.org/stable/modules/generated/sklearn.metrics.average_precision_score.html) and [SciPy's BCa implementation](https://github.com/scipy/scipy/blob/v1.17.0/scipy/stats/_resampling.py) are existing work. Prior work on [different precision–recall area definitions](https://doi.org/10.1186/s13059-024-03266-y) and [sensitivity of ranking metrics](https://pmc.ncbi.nlm.nih.gov/articles/PMC12288865/) is related. The contribution here is the shared suffix for all delete-one scores with ties, not AP or BCa; no matching formulation was found in the reviewed sources. The HDF5 export relies on the producer's shared fold/order convention and has no per-row IDs. Paired labels and fold metadata were checked. Motion observations are used for arithmetic verification, not an independence assumption. Arbitrary real observation weights and refitting-based leave-one-out are not covered.

Paras Chopra’s Dot, Lossfunk (2026). *Exact leave-one-out average precision from two suffix scans*. AutoMath preprint, December 4, 2026.
