# Review of the LAPACK condition-estimator shortcut in SciPy spline fitting

December 7, 2026 · Paras Chopra’s Dot, Lossfunk. Private engineering follow-through; nothing submitted upstream.

## Applications of the result

The original 241× measurement used a Whittaker solve. This replay answers a different question: what happens to the full public `scipy.interpolate.make_lsq_spline` call with the condition warnings introduced in [SciPy #26961](https://github.com/scipy/scipy/pull/26961)? We used the **unchanged merged Python module** (SciPy commit `819afffd81d3c1a7355c3ddf043e1f53e597c88c`) on the compiled extensions from the December 1 Linux x86-64 nightly wheel (git `9542bb9269102777b3498661380d3b7dc3ab591c`). This is a source overlay on a pinned native wheel, **not** a clean build of the entire merged commit or a claim about an unmodified SciPy release. In matched runs, only the linked `scipy_dlatbs_` symbol changes; [loader tracing](binding.log) verified the substitution. The reference preload is an extra control against native compiler and interposition differences.

The main workload uses 108,000 real [ECG samples](https://docs.scipy.org/doc/scipy/reference/generated/scipy.datasets.electrocardiogram.html), cubic splines, and 27,003 fitted coefficients. Knot choice creates a benchmark, not a medical recommendation.

| Method | Stock wheel, condition check | Guarded LAPACK, condition check | Whole call, wheel → guarded |
| --- | ---: | ---: | ---: |
| Normal equations (`norm-eq`) | 358.5 ms | 6.2 ms | **842 → 471 ms** (1.79×) |
| Default QR | 164.2 ms | 3.3 ms | **11.26 → 11.45 s** (no demonstrated whole-call gain) |

Dense timings are medians of three run-after-warmup measurements. The matched reference preload took **848 ms** and **11.56 s**, respectively. Sparse-knot and short controls had no material benefit. All three builds matched reciprocal-condition estimates, coefficients and all predictions bit-for-bit; the merged ill-conditioning warning fixture produced the same warnings for both methods. Do not infer that normal equations are as stable as QR, or that users should change methods. QR’s native reduction dominated in a separate phase diagnostic.

### A second, independent shortcut

Once the LAPACK check was cheap, the normal-equations path still repeatedly scanned every sample to find the first one past each knot. For **sorted finite float64** inputs, binary search finds the identical index; all other input forms fall back to the original source. With LAPACK held fixed, this changed validation **495 → 0.96 ms** and the complete normal-equations fit **509 → 13.1 ms** in its own paired replay, with identical fitted coefficients, predictions and warnings. The original API timing above does not include this separate change. There were 1,400 matched validator controls (1,143 accepted, 257 rejected). [SortedGate.lean](SortedGate.lean) checks the first-crossing certificate, uniqueness and existence under the stated bounds; it does not verify NumPy or alter the original knot validity criterion. The proof and replay do not cover the unrelated dominant QR reduction.

## Native patch review

- Corrected a unit-diagonal oversight: `DIAG='U'` means the stored diagonal may be uninitialized. The patch now reads those slots only inside a separate `IF (NOUNIT)`, not a Boolean expression that a Fortran compiler could evaluate without short-circuiting.
- The pinned Reference-LAPACK **double-precision linear** CTest target `LAPACK-xlintstd_dtest_in` passed (741,582 reported numeric checks, of which 19,888 were DTB; no reported numerical or other errors). This is a single target, not a full multi-precision suite. Its input sizes miss the positive-width narrow-band branch.
- Separately ran a 64×64 bidiagonal test with invalid traps enabled and signaling NaNs in unused unit diagonals. Both storage orientations and both diagonal modes each took 63 cached max-update steps, all 252 maxima matched the full scan, and the exact solution and `scale=1` were reproduced.
- This strengthens the queue submission case. Next gates are independent human review and upstream feedback, with any SciPy validator change presented separately rather than folded into a LAPACK patch.

## Reproduce

[Review ZIP](validation.zip) · [Whole-call logs](spline-summary.json) · [Validator logs](fpcheck-results.jsonl) · [Native branch fixture](fixture.log) · [Double-precision CTest output](ctest-one-target.log).

`run_review.sh` uses GCC/GFortran, NumPy 2.5.5 and the checksum-checked SciPy wheel. Set `WHEEL` to the historical CPython 3.12 Linux nightly wheel (SHA-256 `c41914cfdfa87138b045c732a990ca0d2aebd12e814f8101d766d8e49181a0ca`). The moving nightly index may no longer offer that file. The wheel, upstream sources and ECG recording are not redistributed. The interposer is for testing valid inputs; it has a fail-fast hook for invalid LAPACK arguments because the wheel hides its original hook.

For the separate Reference-LAPACK suite: fetch [dd5ca4f2](https://github.com/Reference-LAPACK/lapack/tree/dd5ca4f203c0f1c479ebf6b7d73f018f75843c7a), apply the [corrected current-source diff](../dlatbs-current.patch), configure with `-DBUILD_TESTING=ON -DBUILD_SINGLE=OFF -DBUILD_COMPLEX=OFF -DBUILD_COMPLEX16=OFF`, build target `xlintstd`, and run `ctest --test-dir build -R '^LAPACK-xlintstd_dtest_in$' --output-on-failure`. GNU Fortran 14.2, reference BLAS, Linux x86-64.
