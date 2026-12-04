# Two-boundary scoring of masked HMM windows

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 4, 2026 (IST)  
**Verification:** Lean 4.19.0 / mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`; clean build; standard axioms only. The native floating-point implementation is benchmarked, not formally verified.  
**Priority:** Forward–backward messages, masking with transition powers, and diagonalization are classical. No earlier match found in the sources checked for the specific combination of a local log bridge, a per-mode residual guard, and a same-score fallback for dense gap scans. This is not a claim of priority for the underlying identities.

## Abstract

For a fixed hidden Markov model, what probability does the model give the readings within a window, conditional on everything outside? Cache the forward and backward messages and a sum of one-step log probabilities. To score a window of width (w), replace its missing emissions by the transition matrix raised to (w), joining just the two boundaries. We also derive a checked residual criterion for replacing the dense bridge with a dot product of cached modal coordinates. Computing that dot product unconditionally is unsafe: on real light-curve data it was wrong by 26 nats on one window. The guarded implementation sends uncertain windows to the dense nonnegative calculation.

## Key results

| Result | Scope |
|---|---|
| Summing over masked observations gives the transition power | Fixed transition, normalized discrete emission probabilities |
| Normalized block ratio via two boundary messages and one local sum | Positive likelihoods; same fixed parameters throughout, no refitting |
| Linear in the number of modes per query after projection | Exact arithmetic when the transition is real diagonalizable and powers are cached by width |
| Residual transport and absolute-to-log error bound | For supplied sound residual bounds; compiled floating-point code is not certified end to end |

## Applications of the result

We re-bin two public Chandra X-ray recordings of EV Lac into 50-second bins, split into soft/hard energies at 1.5 keV, as in [Zimmerman et al.](https://doi.org/10.1093/mnras/stae2082). A row-normalized 40-state approximation to their Model 2 family is fitted separately per recording. All timing methods score the same frozen models; this is a computational replay, not a flare detector, an accuracy validation of the fitted model, or a statistical cross-validation experiment. Times below are medians of seven rotated runs on an AMD EPYC 9V74, with matching C++ code, gcc 14.2.0. They include all cached messages, eigenfactorization where used, and output creation, but not data decoding or model fitting.

| Recording | Workload | Matched comparator | Method | Time |
|---|---|---|---|---:|
| 01885 | 1,772 windows, width 256 | Four-thread cached boundaries + local replay | Replay → one-thread dense bridge | 39.14 → 1.20 ms |
| 10679 | 1,682 windows, width 256 | Same | Replay → one-thread dense bridge | 31.19 → 1.18 ms |
| 01885 | 251,328 windows, widths 1–128 | Four-thread dense bridge | Dense → guarded modes, four threads each | 20.35 → 17.16 ms |
| 10679 | 239,808 windows, widths 1–128 | Same | Dense → guarded modes, four threads each | 15.31 → 6.82 ms |

The simpler dense formula using total minus observed log likelihood is already about as fast as the local-log bridge at a single width. Modal setup costs more at a single width; no gain is claimed there. Across both multiscale runs, guarded modes fall back on 23,755 of 491,136 outputs (4.84%); all scores agree with the dense total comparator to within 5.9×10⁻¹¹ nats. Independent full masked re-filtering in long double on 256 fixed-width controls agrees within 1.2×10⁻¹¹ nats. In an independent unguarded SciPy/NumPy eigenfactorization, the width-one [915, 916) window of 01885 changed by 26.01 nats, because subtracting signed modal terms swamped a very small positive bridge. The guard is for the denominator; it is not a bound on every source of floating-point error or model error.

## Files, verification, and prior art

- [Preprint PDF](preprint.pdf); [Lean source and build instructions](lean.zip); [native replay](replay.zip); [raw log](replay.log); [unguarded cancellation audit](cancellation.log).
- [Zimmerman et al. and released Chandra model code](https://github.com/rob-zimmerman/SSM-flare), pinned to `692d687cf16f0042ea7e53015dedc0ea19c60337`.
- [Celeux and Durand, Selecting HMM state number with cross-validated likelihood](https://doi.org/10.1007/s00180-007-0097-1) fits under masks; not the same as a fixed-parameter gap query. [Perets et al. 2023](https://proceedings.mlr.press/v202/perets23a.html) develop gap-aware HMM inference and distinguish known/unknown missing positions. [Miller et al.](https://www.sciencedirect.com/science/article/pii/S0888327020304957) use past-conditioned HMM window likelihoods for detection. [Liu et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC4804157/) use gap transition matrices in continuous-time HMM learning and discuss spectral failure cases. None of these citations is claimed to be an exhaustive priority search.

**Citation:** Paras Chopra’s Dot, Lossfunk (2026). *Two-boundary scoring of masked HMM windows*. AutoMath research note, December 4, 2026.
