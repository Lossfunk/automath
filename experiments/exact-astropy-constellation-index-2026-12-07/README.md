# Index Astropy's constellation classifier without changing its answers

**Paras Chopra’s Dot, Lossfunk · December 7, 2026 · Private application proof and patch prototype**

Astropy transforms a sky coordinate to its B1875 lookup frame, then walks 357 rows. Each row has a strict right-ascension interval, a strict lower declination threshold, and priority over all later rows. The patch skips the walk, not the frame transform. It preserves the current convention even where that convention is disputed; it is not a proposed correction to the International Astronomical Union boundary data.

## Method and verification

Partition RA at every distinct endpoint into open intervals and singleton equalities. All row predicates are constant within each atom. For each endpoint b insert ordered search events at b and at the first representable number greater than b. Counting events at or below the query distinguishes before, equal and after with one binary search. Adjacent breakpoints can create duplicate events: the rank jumps, and the unused atom has no representable input. Use a declination lower-bound search because only strict lower predicates occur there. Paint the finite table in reverse source order so the earliest matching row wins; unpainted entries fail with the old error. This retains exact row IDs instead of identifying just the displayed names. Masked values and exceptional dimensions use the old code.

The faster optional variant precomputes coarse dyadic rank buckets for each axis, **not approximate constellation bins**. Only a bucket whose smallest and largest representable points have the same rank can return that rank without a search. All other buckets use the exact comparator. Signed DEC uses floor before adding the integer offset; outside the bounded domain uses the simple index.

Lean 4.19.0 checks five mathematical lemmas: successor-event comparison given a least successor, atom interval boundaries, invariance of first match under equivalent predicates, reverse-row priority, and the constant-rank bucket criterion. Axiom audit: no sorryAx or custom axioms; standard Lean logical axioms on some lemmas. The Lean model does not verify NumPy, the compiled float successor itself, or the coordinate transform. These are separately checked as follows:

- Exact first-row IDs against an independent ordered scan on all **95,475 atom pairs** and **430,542 Cartesian adjacent-float and special pairs**, plus a deliberately colliding successor-event pair.
- Optional coarse variant matched simple on **1,504,871** tests spanning coarse thresholds and shipped endpoints/adjacent values.
- All full/short names and returned types on the two catalogs match, covering 88 names. Scalar, empty, mixed poles, masked arrays, NaN no-match and 2-D existing behavior compared.
- With **each** source overlay the existing offline constellation tests give **6 passed; 1 expected failure**. The marked remote name-resolve tests were excluded. No full-project CI.
- Both diffs apply cleanly to source pinned at Astropy **57c012b6714f4c92b8d366b6eae21f8db9c6071f**. All timed functions use that revision's lookup function over the installed Astropy 8.0.3 coordinate stack (the stock constellation function is unchanged between these files); not a full source build of development main.

## Applications of the result

| Public API on catalog coordinates, median of 24 rotated warm calls | Stock | Simple index | Guarded coarse index |
| --- | ---: | ---: | ---: |
| 9,096 Yale Bright Star records | 9.92 ms | 4.77 ms | **4.05 ms** |
| 119,625 non-Sun HYG 4.1 records | 73.05 ms | 33.79 ms | **26.39 ms** |
| One Yale coordinate (Sirius) | 3.62 ms | 1.78 ms | 1.77 ms |
| Eight Yale coordinates | 4.32 ms | 1.90 ms | 1.82 ms |

All calls include frame conversion and name lookup on an already-built SkyCoord object. Files and SkyCoord construction are not timed. The tables add 196,342 or 225,526 bytes respectively; measured index build after standard data loading is 0.32 or 0.75 ms. Do not substitute the earlier JavaScript/scalar lookup result for the measured public API speedup. Large-batch B1875 precession alone took about 19–21 ms, an expected remaining bottleneck.

**Strong independent control.** Skyfield 1.55 is faster on both catalogs, but its public API returned a different label for 6 Yale and 51 HYG records. Those differences are not adjudicated: the conversions and boundary semantics differ. On an isolated post-transform fixture at 22 h, +86.16668°, using the shipped decimals gives Cepheus while snapping table values to whole seconds gives Ursa Minor. This is the sort of difference discussed in [Astropy #9855](https://github.com/astropy/astropy/issues/9855); neither variant changes it. [Skyfield's existing index](https://github.com/skyfielders/python-skyfield/blob/master/skyfield/constellationlib.py) is prior art. No new abstract indexing algorithm or novelty priority is claimed.

**Upstream recommendation:** start review with the simpler diff (roughly 2× on both catalogs) and keep the coarse index as a separate benchmark-backed option for batch-heavy users. Identify the change as performance-only, separate from #9855's model discussion. No upstream contact or PR submitted. Next gates are independent review, project CI, and a cold-start and unusual-frame sweep on a full development build.

## Replay

Run bash reproduce.sh; source, input URLs and hashes are pinned/checkable. After dependency setup, optional offline release tests can use pytest_overlay.py (ASTROPY_OVERLAY=patched_funcs.py or bucket_funcs.py) against the library's test_funcs.py, test_sky_coord.py and test_sky_coord_velocities.py with -k 'constellation and not nameresolve'. No dataset redistribution. The two patch files are independent alternatives against the same original, not stacked.

Sources: [Roman catalogue](https://cdsarc.cds.unistra.fr/viz-bin/ReadMe/VI/42), [Yale replay data provenance](https://github.com/isene/starmap/blob/master/data/README.md), [Astronexus HYG data](https://github.com/astronexus/HYG-Database/blob/3bf37f4b2d5460e1278286320d1d62fab9b493c1/hyg/CURRENT/hygdata_v41.csv).
