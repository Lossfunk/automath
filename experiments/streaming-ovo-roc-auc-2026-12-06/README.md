# Exact one-vs-one multiclass ROC AUC without rebuilding binary ROC curves

## Applications of the result

A tested, NumPy-only local scikit-learn patch reuses ranks when scoring classifiers with many labels. Its target is `roc_auc_score(..., multi_class="ovo")`, not training, inference, binary AUC or one-vs-rest AUC. scikit-learn normally builds two binary ROC calculations for every pair. Instead, sort the true-positive scores in each class's column once. Every other row tells you how many of those positives beat or tied it; add that count to its true class's bucket. Process one column at a time. The score is the same in exact arithmetic.

| Held-out random-forest predictions | Stock 1.9.1 | NumPy streaming prototype | Optimized C++ per-pair merge |
| --- | ---: | ---: | ---: |
| [UCI Letter](https://archive.ics.uci.edu/dataset/59/letter+recognition), 4,000 rows × 26 labels | 273 ms | 5.01 ms | 3.13 ms |
| [UCI 100 Plant Species](https://archive.ics.uci.edu/dataset/241/one+hundred+plant+species+leaves+data+set), shape descriptor, 400 rows × 100 labels | 3.35 s | 2.73 ms | 1.35 ms |

Seven interleaved runs including stock API validation and final averaging, excluding fit and predictions. Letter macro score 0.9994757653971656; all paths within floating-point rounding. Leaf macro score 0.9820328282828282. Leaf uses shape only: the descriptor tables are not aligned for a safe row-number join. The dedicated C++ grouped-count prototype took 2.72 ms on Letter and 1.40 ms on Leaf. The large gain over scikit-learn does not mean grouped counting is far faster than all optimized native implementations.

**Full fit → predict → score:** on the same leaf split, running the same 128-tree random forest reduced pipeline wall time from **5.54 s to 1.62 s** (three paired runs), with the identical probability matrix. Scoring alone was 3.86 s → 3.36 ms in that run. An earlier matched run, before adding the three-class guard, gave 5.10 s → 1.53 s. All fits and scores were single-process CPU; file read excluded.

**Memory:** streaming needs O(rows + observed labels) extra scratch instead of a pair table. On synthetic dense 4,096 × 2,048 probabilities, process peak RSS was 360 MiB for an otherwise similar NumPy implementation keeping the pair matrix versus 200 MiB for streaming (already about 199 MiB after loading the input/common stack). There is no claim of saving the input probability matrix. Same weighted AUC. The 75,000-row, three-class synthetic control was slower in the NumPy prototype (62.9 vs 58.9 ms); the patch keeps stock when there are at most three observed classes.

### Mathematical mechanism

For a true class i, let L and U be the counts of its own scores strictly below and at-or-below a competing row's score in column i. With n_i positives, the doubled win-plus-half-tie numerator from that row is 2n_i-L-U. Sum these integers by competing class j, divide by 2n_i n_j, and obtain the directed AUC A_ij. The original [Hand–Till metric](https://doi.org/10.1023/A:1010920819831) averages (A_ij+A_ji)/2. Summing the directed terms directly needs no pair matrix. For weighted averaging, each directed term carries n_i+n_j; total unordered pair prevalence mass is (K−1)N because each class occurs in K−1 pairs. A conservative size guard keeps all doubled integer bucket accumulations exactly representable in the float64 bincount. Final rounding/reassociation can differ slightly from the trapezoid calculation; this does not claim bit-identical scores.

Lean 4.19.0 checks the rank-boundary identity, additive grouping and denominator algebra (the last uses Mathlib c44e0c8e), not NumPy or the whole metric implementation. Native tests used 450 exhaustive direct-comparison fixtures (boundaries, ties, absent labels and float types), max API deviation 3.33e−16. The patched wheel passed 254 release ranking tests, with a locally supplied three-seed fixture for the standalone test file.

### Reproduce and upstream status

`numpy-ovo.diff` targets development source 92040160de3c6ce20b53c6456dc5f42a771b5f14. The same helper/guard was actually run with scikit-learn 1.9.1's wheel and its corresponding test file; no full development build was performed. Use NumPy 2.5.5, scikit-learn 1.9.1, Python 3.12, pytest and a C++17 compiler. In a disposable environment, run `bash fetch.sh`, `python prepare.py`, `python replay.py check`, `python replay.py plant`, and `python memory.py stream`. To install the local change in that disposable wheel, run `python build_patch.py "$(python -c 'import sklearn.metrics._ranking as m; print(m.__file__)')" apply`, then `python pipeline.py` and `python -m pytest -q test_ranking.py`. Set OPENBLAS_NUM_THREADS and OMP_NUM_THREADS to 1. The benchmark runner explicitly selects stock versus prototype even with the patch present.

The patch also falls back for non-NumPy input or workloads beyond the exact-accumulator guard, and does not alter validations. Related literature established the rank definition; this is a practical implementation and benchmark, not a novel AUC definition. Reserve an upstream issue for human-written evidence after approval and check [scikit-learn's contribution policy](https://scikit-learn.org/stable/developers/contributing.html). Nothing was posted.
