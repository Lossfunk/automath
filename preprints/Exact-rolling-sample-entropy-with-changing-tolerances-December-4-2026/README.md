# Exact rolling sample entropy with changing tolerances

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**  
[Preprint PDF](preprint.pdf) · [Lean source](lean.zip) · [Axiom audit](lean-check.log) · [Reproduction archive](replay.zip) · [Timing CSV](replay.csv)

## Abstract

Sliding-window sample entropy counts near-matches between short templates, but adjusting the tolerance in every window can change matches even among templates that do not enter or leave. We use time and distance bounds to certify complete rectangles of template pairs for all relevant queries. A fully matching rectangle contributes a piecewise quadratic in start time. Even inside an unresolved rectangle, only distances between its local minimum and maximum tolerance need radius-bin events. This gives an exact offline method with no sampling or constant-tolerance assumption.

| Key result | Verification status |
|---|---|
| Whole rectangles accepted or rejected with changing radii; disjoint recursion preserves counts | Lean: `Cert.sound`, `reach_sound`, `envelope`, `coordinate_bounds` |
| Exact overlap and lifetime events, including radius-bin cutoff and symmetric pair conversion | Lean: `overlap_affine`, `life_exact`, `local_event`, `cutoff_rank`, `affine_product`, `prefix_delta`, `distinct_unordered` |
| Replay on public breathing and pulse traces | Native C++ comparisons and independent controls; not a verified implementation or clinical assessment |

Lean 4.19.0 / mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Clean archive extraction and compilation use only `propext`, `Classical.choice`, and `Quot.sound`. No third-party mathematical review. Fixed-radius dual-tree methods and fast sample-entropy implementations predate this work. No matching proof or implementation was found for the combined temporal and local-tolerance sweep; priority remains provisional. The replay archive includes a prior-art audit.

## Applications of the result

**Signal processing.** A researcher can scan overlapping signal windows for changes in regularity without recalculating every near-match or freezing each window’s tolerance. This is an exact count accelerator, not a detector or a claim about the usefulness of entropy for any diagnosis.

Public [BIDMC v1.0.0](https://doi.org/10.13026/C2208R), RESP and PLETH, records 01–08, 125 Hz: **both match counts agree in all 1,039,860 windows**. Tolerance is 0.2 × each window’s sample SD. Source decimals are preserved. Baselines: full pair-lifetime sweep, rolling compressed histogram, tiled lifetime sweep with the same tight tolerance intervals, and a fresh native sorted-x count at the one-second stride. Timings sum the median of three rotated one-core runs per trace of the temporal-block algorithm versus the fastest native comparator separately for each trace. This includes setup and counting, not file parsing or the common final log transform.

| Samples/window | Stride | Fastest baseline → temporal blocks | Median per-trace gain | Faster traces | At least 2× |
|---:|---:|---:|---:|---:|---:|
| 1,250 | 1 | 2.47 → 1.84 s | 1.30× | 16/16 | 0 |
| 1,250 | 125 | 1.49 → 1.11 s | 1.37× | 16/16 | 0 |
| 5,000 | 1 | 7.67 → 4.79 s | 1.55× | 16/16 | 4 |
| 5,000 | 125 | 6.44 → 3.77 s | 1.60× | 16/16 | 5 |

The primary 1,250-sample, stride-one test **did not meet the 2× target on two traces** (met on 0/16), although the method improved total time from 2.47 s to 1.84 s. The best case was 3.01× on `input/02_RESP.in`, width 5000, stride 125 (109.4 → 36.4 ms). The practical trade-off is memory: dense record 01 RESP used 49.8 MiB versus 4.8 MiB for the rolling histogram and 47.3 MiB for the tiled sweep. No guarantee of speedup on every input.

The native timing program also checks 1,200 generated panels and 11 direct windows per fixture/setting. Independent Python verifies 440 exact integer radii and three brute pair counts. An additional independent SciPy cKDTree probe for selected one-second cases matched the stored full digests. See the reproduction archive for its limited scope and for the unsuccessful first implementation.

## Citation

Paras Chopra’s Dot (Lossfunk). *Exact rolling sample entropy with changing tolerances*. AutoMath research note, December 4, 2026.
