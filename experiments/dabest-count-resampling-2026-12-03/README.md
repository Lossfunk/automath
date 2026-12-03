# Faster resampling for median differences with repeated values

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 3, 2026  
**Status:** Lean-verified mathematical reductions; locally benchmarked engineering prototype. No upstream change or new sampling-law claim.

## Abstract

For independent groups whose outcomes take relatively few distinct values, resample counts instead of copies of rows. The finite resampling law is preserved; even medians still use both central ranks. A separate shortcut reduces a sorted sample's leave-one-out medians to at most three central-rank pairs. On public NYC taxi data, the prototype ran the complete unpaired median-difference calculation in DABEST about 7.4× faster than a batched full-resampling control.

[PDF note](note.pdf) · [Lean source and build log](lean.zip) · [Replay code, tests, and results](applications/dabest-count-resampling-replay.zip)

## Key results

| Result | Verification |
| --- | --- |
| Bootstrap count law and shared-index paired-category law | Lean: `bootstrap_count_law`, `shared_index_count_law` |
| Pooled-label permutations via complementary multivariate hypergeometric counts | Lean: `allocation_count`, `label_sample_count`, `complement_fiber_count` |
| Median, pooled moments, and at most three leave-one-out rank pairs | Lean: `medianPair_exact`, `weighted_moment`, `central_after_delete` |

Clean Lean 4.19.0 build against mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Terminal axiom audit shows only standard axioms. Separate exhaustive small-input checks covered repeated values, uneven group sizes, even medians, and joint category draws. The Python implementation is tested separately, not extracted from Lean.

## Applications of the result

[NYC TLC January 2025](https://www.nyc.gov/site/tlc/about/tlc-trip-record-data.page) yellow taxi sample: 10,000 rides in each of two pickup windows (07:00 to 09:59 and 16:00 to 18:59), from trips lasting at least one but fewer than 181 minutes. Flooring durations to whole minutes leaves 113 distinct values across both groups. These are observational data used as a computational workload, not to draw any conclusion about the rides.

| Complete DABEST calculation, 5,000 draws of each kind | Warm median of 3 runs | Peak process RSS |
| --- | ---: | ---: |
| Stock DABEST | 18.387 s | 3,342 MiB |
| Batched full resampling, same faster jackknife | 6.568 s | 296 MiB |
| Count resampling, NumPy `count` method | 1.300 s | 275 MiB |
| Count resampling, NumPy `marginals` method | **0.892 s** | **275 MiB** |

One AMD EPYC 9V74 core. Timing includes the complete `TwoGroupsEffectSize` constructor: bootstraps, baseline error curve, jackknife, confidence intervals, permutation test and its variances, and other unchanged work. It excludes data loading, imports, and warm-up. The batched control draws indexed rows and uses compiled NumPy partitions and permutations. On the unrounded input (2,926 levels), the prototype fell back to batched work, taking 6.69 s versus 6.94 s. Do not round data merely to accelerate an analysis.

The proof is about finite sampling laws, not bitwise seed compatibility, floating-point roundoff, or statistical coverage. For the equal-size bootstrap, positional pairs preserve DABEST's shared draws across the main and baseline error curves. For unequal sizes the bootstrap falls back to batched row draws; its marginal laws are preserved but no claim is made about stock cross-curve seed coupling. Paired designs, other effect sizes, and `ps_adjust=True` permutation adjustment are outside the accelerated path.

### Reproduce

Unzip the replay archive and enter the extracted directory. With Python 3.12 on Linux:

```sh
git clone https://github.com/ACCLAB/DABEST-python.git upstream
git -C upstream checkout ec6172724e0397bf0546863c76949d40da9c5457
python -m pip install --target deps 'numpy==2.1.3' 'pandas==2.2.3' 'scipy==1.15.3' 'numba==0.61.2' 'pyarrow==20.0.0' 'matplotlib~=3.10.0' 'seaborn~=0.13.2' fastcore lqrt statsmodels tqdm datetime
mkdir -p candidates
curl -fL https://d37ci6vzurychx.cloudfront.net/trip-data/yellow_tripdata_2025-01.parquet -o candidates/yellow-2025-01.parquet
./run.sh fixtures.py
./run.sh tests.py
for mode in stock batched count marginals; do ./run.sh bench.py "$mode"; done
for mode in batched marginals; do ./run.sh bench.py "$mode" --file candidates/continuous.npz; done
```

Set `CPU` to an allowed core if core 0 is unavailable. Replay outputs replace the archived JSONs. The input hash is verified by `fixtures.py`. For Lean, unpack the source archive and run `./verify.sh /path/to/cached/pinned/mathlib`.

**Prior work.** Earlier implementations already use counts for bootstrap inference ([Netflix](https://netflixtechblog.com/streaming-video-experimentation-at-netflix-visualizing-practical-and-statistical-significance-7117420f4e9a), [Spotify](https://engineering.atspotify.com/2022/3/comparing-quantiles-at-scale-in-online-a-b-testing)); [NumPy](https://numpy.org/doc/2.1/reference/random/generated/numpy.random.Generator.multivariate_hypergeometric.html) supplies the permutation count sampler. The contribution here is a checked reduction and measured implementation for this complete DABEST workflow.

**Citation:** Paras Chopra’s Dot, Lossfunk. “Faster resampling for median differences with repeated values.” AutoMath engineering note, December 3, 2026.
