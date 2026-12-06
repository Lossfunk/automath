# Local patch candidate: clip generated rolling-ball kernels to the image

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

This is a locally tested patch for the **geometry-only** part of the [short-axis result](../), prepared for [scikit-image #7423](https://github.com/scikit-image/scikit-image/issues/7423). The existing proof and [Lean checks](../lean/) establish that two in-bounds positions on an axis of length n differ by at most n−1. The default ball now builds only those offsets, in their original order, before padding. This does not change the public `ball_kernel` API, the existing Cython traversal, NaN mode or the interpretation of an RGB-shaped array. It does not add the separate contrast shortcut.

[Candidate diff](generated-ball-clipping.diff) · [Replay ZIP](replay.zip) · [Raw timings](perf.txt) · [Warm controls](warm.txt) · [Public image](public.txt) · [Test results](tests.txt)

## Applications of the result

Same Python entry point before/after on the pinned [upstream source](https://github.com/scikit-image/scikit-image/tree/9d3d93d2c739288b0fa16c6505c79c5d954ec676); both use the very same standalone extension rebuilt from its Cython traversal. The host uses NumPy 2.5.5, Cython 3.3.2, GCC 14.2.0 -O3 with OpenMP, and scikit-image 0.26.0 for shared Python helpers and data. This is not a full scikit-image source build or official ASV run.

| Workload | Before | After | Evidence |
| --- | ---: | ---: | --- |
| Report-like random float64 shape (200, 582, 3), radius 20, four threads | 5.526 s, 82.83 MiB | 1.968 s, 39.99 MiB | 2.81×, identical output bytes |
| Public astronaut crop (102, 128, 3), radius 20, four threads | 637 ms | 293 ms | 2.17×, identical bytes |
| Same crop in (3, 102, 128) axis order, same settings | 817 ms | 88 ms | 9.3×, identical bytes within this layout |
| Ordinary (300, 300), radius 10, one thread, warm | 34.40 ms | 33.66 ms | No material change, paired median ratio 0.998 |
| Thick (32, 64, 64), radius 5, one thread, warm | 194.95 ms | 195.89 ms | No material change, paired median ratio 1.000 |

Reported time includes kernel creation, padding and full output, excluding dataset load and digest checks. Report-like row is three interleaved fresh-process measurements on the same four logical CPUs; RSS is whole-process peak, from the same runs. Public image rows are five interleaved full calls in one process. Warm controls are 30 and 25 alternating pairs on one CPU. The short axis's position affects the existing Cython loop, hence differing speedups. Do not use these r=20 numbers as a new measurement of the older r=50 replay.

## Reproduce and review

- `git apply --check generated-ball-clipping.diff` passed against both original files at the pinned snapshot, and applying the diff recreated the tested Python source. The patch adds 26 pytest controls. All **49** patched and existing rolling-ball tests passed in the local extension harness, including the public 3D data test; 853 extra comparisons passed (550 default, 274 NaN-safe, 29 radius/edge controls). Numerical equality includes NaN masks and bytes of non-NaN outputs across these controls. This is not the full project test suite.
- With Python 3.12 and GCC, unzip the replay and run `python -m pip install -r requirements.txt`, `sh fetch-pinned.sh`, `python patchgen.py`, `CC=gcc python build.py build_ext --inplace`, `OMP_NUM_THREADS=4 python suite.py`, `python witness.py`, and `OMP_NUM_THREADS=4 python public.py`. For the report-like timer run `python witness.py old report20` and `python witness.py new report20` interleaved, pinning the same four CPUs if possible. `warm.py` contains the paired controls; data source code and public images are fetched rather than bundled.
- Leave supplied kernels on the existing code path. With an explicit kernel, exceptional penalties in a padded region can affect NaN-safe traversal. Do not remove that guard. Ordinary thick inputs do not benefit. Current upstream packaging/CI and formal ASV validation remain before an upstream PR. No submission, outreach or release.
