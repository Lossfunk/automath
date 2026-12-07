# Stop rescanning banded solves during LAPACK condition estimation

December 7, 2026 · Paras Chopra’s Dot, Lossfunk · Locally tested Reference-LAPACK patch candidate; not submitted.

[SciPy #26988](https://github.com/scipy/scipy/issues/26988) reports that `DPBCON` and `DTBCON` can take quadratic time even when very few neighboring variables interact. Both can enter the careful, non-transposed `DLATBS` triangular solve. The solve checks the largest remaining magnitude at each column to protect against overflow, but originally rescans the entire remainder to get it. A SciPy maintainer pointed to Reference-LAPACK as the appropriate upstream.

## Later validation

[Review in the actual SciPy spline API](validation/): the patched condition check reduced the whole normal-equations fit **842 → 471 ms**, with the same estimate, coefficients, predictions and warnings. Default QR showed no whole-call improvement. The candidate now preserves unused unit-diagonal storage and passes the pinned double-precision linear suite plus an instrumented narrow-band fixture. A separate sorted-input validator shortcut is documented alongside the review; it is not part of the LAPACK diff.

## Applications of the result

We smoothed 108,000 measurements from SciPy’s [public MIT-BIH ECG excerpt](https://docs.scipy.org/doc/scipy/reference/generated/scipy.datasets.electrocardiogram.html) with the standard [Whittaker smoothing system](https://pybaselines.readthedocs.io/en/stable/algorithms/whittaker.html) `A = I + λDᵀD`, using second differences. Each timed run assembles the bands, factors the matrix, estimates its reciprocal condition number, and solves for the curve. **This is an explicitly condition-checked replay**, not a claim that an unmodified SciPy or pybaselines smoothing API automatically got faster, and not a claim about clinical signal quality.

**5.65 s → 23.5 ms (241×)** versus the packaged-wheel baseline on all 108,000 samples. The paired reference build took 5.72 s.

| Workload | Reference LAPACK | Stock wheel | Guarded patch | No diagnostic |
| --- | ---: | ---: | ---: | ---: |
| 4,000 samples, λ=36 | 8.589 ms | 8.166 ms | **0.887 ms** | 0.254 ms |
| 16,000 samples, λ=36 | 130.474 ms | 129.689 ms | **3.774 ms** | 1.084 ms |
| 108,000 samples, λ=36 | 5,718.027 ms | 5,645.349 ms | **23.458 ms** | 6.600 ms |
| 108,000 samples, λ=0.0002 | 25.299 ms | 25.829 ms | 26.514 ms | 7.423 ms |
| 108,000 samples, λ=4500 | 5,217.617 ms | 4,930.841 ms | **25.315 ms** | 6.526 ms |

The full run returned the same 108,000 output doubles bit-for-bit. With aligned workspace, the estimated reciprocal condition numbers also matched bit-for-bit in this table. It remains an estimate, not an exact mathematical condition number. Naively disabling the check would be faster but removes the diagnostic. Timings are medians of three single-process runs, Linux x86-64, AMD EPYC 9V74, GNU Fortran 14.2, SciPy 1.18.1 wheel/OpenBLAS, NumPy 2.5.5, float64. Source reads, Python startup and compilation are excluded. The reference and patched builds call the same packaged BLAS; the separate packaged-wheel baseline calls its original LAPACK symbols directly. No memory/RSS benchmark is claimed.

### Independent upstream reproducer

The reporter’s seeded 64,000-column, bandwidth-three matrix, with the factor already built. The estimated value matched bit-for-bit among builds for each routine.

- `DPBCON`: stock wheel **2,115.769 ms**, matched reference **2,149.928 ms**, patched **12.593 ms**.
- `DTBCON`: stock wheel **1,228.846 ms**, matched reference **1,274.404 ms**, patched **6.901 ms**.

### What changes mathematically

Only the next `kd` still-unsolved entries can be touched by the preceding column updates. Cache the index of the largest initial magnitude in each far prefix or suffix. All the far entries change only by a common global scale, or all reset to zero on a singular restart; uniform multiplication with symmetric monotone rounding cannot make a cached maximizer stop being a maximizer. Read the **current value at that index**, not its old value, then compare against the small live band. The max-search portion goes from a quadratic sequence of scans to `O(n (kd+1))`, with one n-element integer array (about 0.41 MiB at 108,000 on the tested build). This does not remove any overflow checks and does not promise linear overall runtime when exceptional whole-vector scaling itself recurs.

[Frontier.lean](Frontier.lean) checks the upper/lower indices, preservation of a maximizer under a common monotone map, the reset, one-pass cache construction, and recombination of band and tail. Six checked declarations, Lean 4.19.0, no sorry axioms. This is not a formal verification of IEEE operations, the compiled Fortran, LAPACK’s other arithmetic, or timing.

Also checked: **2,880** bitwise `DLATBS` comparisons, including singular inputs, scaling, band edges, transpose, unit diagonal, and both norm-input modes; **320** bitwise `DTBCON` comparisons including upper and lower storage; and six directed-rounding bypass cases. The new branch is guarded, double precision only, and restricted to the slow non-transposed narrow band; it goes back to the existing scan if finite checks fail, non-nearest rounding, wide bands, small n, or failed allocation. Known tridiagonal specialization `DPTCON` remains faster on the tridiagonal control.

### Contribution status and replay

- [Diff for current Reference-LAPACK](dlatbs-current.patch) applies without fuzz and compiles as fixed-form Fortran at pinned source [dd5ca4f2](https://github.com/Reference-LAPACK/lapack/blob/dd5ca4f203c0f1c479ebf6b7d73f018f75843c7a/SRC/dlatbs.f). [Release diff](dlatbs.patch) is the one built and timed against v3.12.1. The [targeted double-precision native review](validation/) is complete. Independent review, other precisions, and wider portability checks remain.
- No upstream issue, comment or PR submitted. Candidate for independently reviewed evidence via the existing issue and/or the appropriate Reference-LAPACK channel. Follow [SciPy’s contribution policy](https://docs.scipy.org/doc/scipy/dev/conduct/ai_policy.html).
- [Replay bundle](replay.zip) · [raw results](results.log) · [Lean output](verification.log) · [pre-test hypothesis](PLAN.md).

The bundle fetches the licensed LAPACK sources and public data by checksum rather than redistributing them. On Linux x86-64 with GCC, GFortran, and the pinned SciPy wheel:

```sh
python -m pip install -r requirements.txt
sh fetch.sh
export OPENBLAS="$(python -c 'from pathlib import Path; import scipy; print(next(Path(scipy.__file__).parent.parent.joinpath("scipy.libs").glob("libscipy_openblas-*.so")))')"
sh build.sh
OPENBLAS_NUM_THREADS=1 python replay.py
OPENBLAS_NUM_THREADS=1 python issue_replay.py
lean Frontier.lean
```
