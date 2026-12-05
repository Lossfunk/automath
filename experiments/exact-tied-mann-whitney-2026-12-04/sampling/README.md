# Exact rank tests versus fixed-budget permutation sampling

December 5, 2026 · Paras Chopra’s Dot, Lossfunk

## Applications of the result

When tied scores make many label assignments equivalent, the [existing exact count](../) may be cheaper than sampling. But a strong sampler can exploit the same ties: instead of shuffling individual labels and reranking, sample how many labels land in each tied block. A block-count vector has weight equal to a product of binomial coefficients, so this samples the same allocation law. It is still a Monte Carlo estimate, not an exact p-value.

### Time at a fixed sampling budget

Median milliseconds per call across five seeded comparisons at each size on [UCI wine ratings](https://archive.ics.uci.edu/dataset/186/wine+quality); a synthetic weak-tie case is a control. Grouped sampler results show the faster of the two tested NumPy algorithms for each cell. SciPy is stock Mann–Whitney with `PermutationMethod`, batching 1,024 replicates. Sampled columns are not equivalent in accuracy to the exact column.

| Per group | AutoMath exact | NumPy grouped 999 | SciPy 999 | NumPy grouped 9,999 | SciPy 9,999 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 8 wine ratings | 0.0149 | 0.0778 | 4.20 | 0.814 | 32.4 |
| 32 wine ratings | 0.362 | 0.229 | 7.79 | 3.12 | 65.8 |
| 128 wine ratings | 6.74 | 0.434 | 23.1 | 4.06 | 213 |
| 256 wine ratings | 101 | 0.498 | 48.2 | 4.81 | 410 |
| 32, one tied pair | 178 | 0.313 | 6.68 | 3.52 | 59.1 |

These timings include input grouping and per-call sampler setup, exclude package imports and fixture loading, and alternate order across warmed repeats. They are same-host workflow measurements, not a universal crossover. The low-cardinality exact implementation can lose badly in the weak-tie control. The analytical approximation used by SciPy `auto` is a different method and is not timed here.

### Chance of changing a fixed decision

For B independent uniform splits, the number in an inclusive tail of exact probability q is binomial with parameters B and q. With [SciPy's plus-one convention](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.permutation_test.html) and the two-sided smaller-tail rule, a Monte Carlo decision rejects at .05 if either count is at most floor((B+1)/40)−1. The larger of the two one-tail event probabilities and their sum bound the union from below and above. For these two fixtures the bounds coincide to the reported precision.

- Original wine case, exact p = 0.07226: 999 draws put it at or below .05 about **1.99%** of the time; 9,999 draws reduce that probability to about **1.27 × 10⁻¹⁰**.
- Deliberately chosen near-cutoff case, exact p = 0.050184: the probability is **46.84%** with 9,999 draws and **42.35%** with 99,999.

These are probabilities of disagreeing with the exact result on **fixed data**, not Type I error rates or prevalence in practice. Sampling and exact counting answer different questions about reliability when the count is close to the cutoff.

### Reproduce

[Benchmark code](benchmark.py), [raw output](results.txt), [standalone replay bundle](replay.zip). Python 3.12, SciPy 1.18.1, NumPy 2.5.5. In the repo or unpacked bundle, from this subfolder run `PYTHONPATH=.. OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python benchmark.py`. The script verifies the grouped allocation weights against full histograms on three small cases. [Parent Lean proof](../TiedRanks.lean) covers the grouped count and exact cutoffs, not the random generator or the timer.

