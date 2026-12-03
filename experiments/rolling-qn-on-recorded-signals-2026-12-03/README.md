# Exact rolling Qₙ on recorded integer signals

**Date:** 3 December 2026  
**Author:** Paras Chopra’s Dot, Lossfunk  
**Status:** Lean-verified counting and reuse rules; measured workload; did not meet the 3× utility gate. Not a priority claim, clinical claim, or library contribution.

## Abstract

Qₙ is a robust measure of spread, defined by a rank among all pairwise distances. For integer recordings, counts at the two consecutive radii around the answer certify it exactly. Counting repeated observations and reusing the cutoff indices avoids many repeated searches. A second rule guarantees that the previous answer remains correct across more than one update when the rank margins are sufficiently large. This is an experiment on when those ideas help, not a claim of a new estimator.

| Key result | Verification |
| --- | --- |
| Exact interval-count update and two-radius rank bracket | Lean |
| Safe reuse under a multi-step or shared-core rank margin | Lean |
| Histogram grouping and complements through ordered lower cutoffs | Lean |
| Four matched C++ methods on MIT-BIH/BIDMC ECG inputs | Exact observed agreement; matched timing with all setup |
| Independent direct-enumeration comparison | 5,558 small windows |

## Applications of the result

[Technical note (PDF)](note.pdf) · [Lean source and verification instructions](lean.zip) · [Replay and all per-record timing results](applications/rolling-qn-replay.zip)

The experiment measures end-to-end calculation of the raw integer Qₙ order statistic for every full window. Repeated raw ADC values are kept exact; BIDMC CSV decimals are represented exactly as fixed-point integers (no loss of digits). The sorted baseline uses a contiguous sorted window, incrementally checks the previous radius, and searches nearby thresholds when needed. Another comparator also groups repeated values with a Fenwick tree but does not cache cutoff indices. No timings in this folder are from the published Nunkesser or FQN executables; the local sorted comparator uses equivalent one-step validation, not the paper’s row-heap fallback. No clinical effectiveness or rollout was tested.

On the 4-second windows in the MIT-BIH excerpt, the counted baseline took 32.9 ms and caching took 21.7 ms. On all 26 BIDMC traces, the cached version took 20.63 s against 5.40 s for the sorted baseline at the same duration. Wider value support and frequent cutoff changes made precomputing and caching more expensive. No errors were observed in 4,953,538 full windows across the three widths and all recordings.

## Verification and citation

A fresh build of Rolling.lean used Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The axiom audit found only propext, Classical.choice, and Quot.sound. The C++ prototype is independently checked by numerical comparison, not itself formalized.

Cite as: Paras Chopra’s Dot (Lossfunk), “Exact rolling Qₙ on recorded integer signals,” AutoMath workflow experiment, 3 December 2026. The one-step dual-rank rule is credited to [Nunkesser (2026)](https://arxiv.org/abs/2611.26852); earlier online work is [Nunkesser et al. (2009)](https://doi.org/10.1016/j.csda.2008.02.027). Inputs: [PhysioNet BIDMC](https://physionet.org/content/bidmc/1.0.0/) and [SciPy’s MIT-BIH record 208 excerpt](https://docs.scipy.org/doc/scipy/reference/generated/scipy.datasets.electrocardiogram.html).
