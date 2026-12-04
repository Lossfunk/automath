# Exact alignment: a 22-song holdout

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

On 22 held-out Schubert songs, **4.01 → 2.25 s** for exact paths on cached features against tuned low-memory stock; **24.45 → 21.89 s** including WAV-to-timestamps with known-key normalization. Packed matched the dense path on **22/22**. Checking the human marks exposed a key mismatch in the shared feature pipeline; using published recording keys reduced 95th-percentile timing error from **24.40 s to 0.373 s**.

[Original proof and prototype](README.md) · [Replay evidence](holdout-replay.zip) · [Holdout script](holdout.py) · [Input hashes](holdout-inputs.sha256)

## What was frozen before comparison

The test was whether the two-bit trace still saves time when the library’s low-memory mode is tuned under the same **96 MiB process peak RSS budget**, and whether transferring measure boundaries still agrees with the known timings. We used HU33 and SC06 from [Schubert Winterreise v1.0](https://doi.org/10.5281/zenodo.3968389), songs 01 and 14 for development and all 22 other songs for evaluation. Weiß et al. describe how both recordings’ measure positions were manually marked in [§4.1 of the dataset paper](https://doi.org/10.1145/3429743). The holdout is by song, not performer.

The DTAIDistance v2.5.1 sweep tried its default low-memory block size (1,000) and explicit limits of 128, 512, 1,024, 1,536 and 2,048. Lowest sum of development medians among runs within the cap selected **default**. The cap applies to the isolated cached-feature path benchmark. All compared implementations use identical 12-channel quantized chroma, step rules and squared Euclidean objective; paths are checked for valid endpoints, steps and exact integer cost. For one source frame, the time map is the midpoint of the earliest and latest mapped target frames; fractional frame positions interpolate linearly. We match numeric measures by occurrence with equal multiplicities, exclude non-measure markers and out-of-range times, and score both directions. Of 1,319 HU33 and 1,319 SC06 eligible numeric annotations, 1,319 measure pairs survived matching and endpoint checks. Hand-marked times were not used to construct either path.

## Cached features versus one-shot utility

| Method | Sum of per-song median path times | Median of song peak RSS medians | Largest peak RSS | Songs where every run fit the cap |
| --- | ---: | ---: | ---: | ---: |
| Stock dense | 4.366 s | 133.2 MiB | 297.2 MiB | 5/22 |
| Tuned stock low-memory | 4.009 s | 60.6 MiB | 70.8 MiB | 22/22 |
| Packed, no pruning | 2.493 s | 56.1 MiB | 61.4 MiB | 22/22 |
| Packed with pruning | 2.251 s | 55.8 MiB | 61.4 MiB | 22/22 |

Each method ran three times per song, rotated in fresh processes on one pinned AMD EPYC 9V74 logical CPU. Timing includes seed construction, feature casting for stock, and traceback, but excludes reading the cached feature files and all validation. Packed beat the tuned baseline on **22/22** tracks. Even a retrospective oracle selecting whichever measured stock option (dense or tuned) was faster per song while fitting 96 MiB took **3.991 s**. This oracle is a comparison floor for those measured choices, not a deployed policy.

In a separate **warm-file, one-shot** replay covering WAV loading, chroma extraction, alignment and applying the time map, the cumulative time went from **24.035 to 21.880 s** (9.0% less; one fresh-process run per method per song with alternating order). Median process peak RSS went from 131.4 to 131.7 MiB. After the key correction below, the one-shot run including lookup and chroma rotation went from **24.454 to 21.895 s** (10.5% less), with 131.7 → 131.4 MiB median process peak RSS. The cached-feature speedup is not the one-shot speedup.

## Reliability: an exact objective can still produce the wrong musical answer

All four paths had exactly the same objective value on every held-out song. Packed and tuned low-memory stock produced identical transferred timestamps in all 2,638 comparisons. This is an empirical path/tie check, not a theorem about library tie-breaking. [A zero-cost example](check_transfer.py) gives scores of zero for two different paths yet places the same marker at 50 ms versus 25 ms.

More importantly, exact agreement **did not** make the time map musically good. D911-05’s median absolute error was 26.77 s for the shared uncorrected pipeline. Corpus metadata records different keys for 13 held-out songs. In a secondary experiment, motivated after observing the uncorrected errors, we rotated SC06’s chroma by the published key difference. This did not use the human timings, and the key offset was not estimated from the audio. The correction is standard feature alignment, not a new mathematical or novelty claim. The same dynamic program and packed implementation were used, and the no-pruning, dense, tuned and packed objectives still matched. After normalization, packed and tuned-stock timestamps matched on **22/22** songs.

| Chroma representation | Median absolute timing error | 95th percentile | Within 100 ms | Within 250 ms |
| --- | ---: | ---: | ---: | ---: |
| Uncorrected chroma | 985.2 ms | 24395.6 ms | 34.0% | 41.7% |
| Known-key normalization | 41.9 ms | 373.1 ms | 76.9% | 91.6% |

For D911-05 alone, the median fell to 58.1 ms. Even after correction, 36 timestamps missed by more than one second; the largest error was 11.51 s. These results do not establish that any alignment is always accurate, or replace a test on unseen performers or recordings without known keys. The secondary runs check quality and exactness, and the one-shot replay includes lookup and normalization, not automatic key estimation.

## Reproduce

From the proof directory with Python 3.12 and NumPy 2.3.5, SciPy 1.17.0, DTAIDistance 2.5.1, GCC 14.2.0 (substitute allowed logical CPU IDs):

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python fetch_holdout.py
sha256sum -c holdout-inputs.sha256
gcc -O3 -march=native -Wall -Wextra -shared -fPIC band.c -o band.so
taskset -c 2 python holdout.py prepare $(seq -w 1 24)
taskset -c 2 python holdout.py tune
taskset -c 2 python holdout.py audit 01 14
taskset -c 2 python holdout.py audit
taskset -c 2 python one_shot.py >one-shot.jsonl
taskset -c 2 python one_shot.py --normalize >one-shot-keys.jsonl
python holdout.py keyaudit
python check_transfer.py
python summarize.py --write
python key_summary.py
python archive.py
```

The archive includes development timing rows, per-song derived error arrays and timing/RSS rows, and the one-shot observations. No source recordings or annotation files are redistributed. The [Lean source](Escape.lean) and [axiom audit](verification.txt) cover the exact-pruning/encoding mathematics, not the C implementation, chroma selection or real timing accuracy.
