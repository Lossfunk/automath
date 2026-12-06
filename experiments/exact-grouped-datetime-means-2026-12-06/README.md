# Exact timestamp means for grouped xarray and Dask workloads

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Abstract

A missing timestamp is stored as the smallest signed int64 value. Treating that sentinel as a date can make the mean of events in 2025 fall in 1909. Also, converting contemporary nanosecond ticks to floats can erase meaningful digits even without missing values. We reproduced both behaviors through current xarray’s ordinary `groupby(...).mean(skipna=True)` when Flox is enabled. A short exact reduction skips the sentinel, sums two integer pieces plus the valid count, and rounds only after merging groups. It agrees with an independent exact oracle and stays chunk-local in Dask. The underlying issues and limb-splitting idea were already discussed in [Flox issue #520](https://github.com/xarray-contrib/flox/issues/520); this is an independent integration replay and tested mitigation, not a first report.

## Applications of the result

A group containing Jan 1, 2025 at +15 ns, missing, and +19 ns should average to +17 ns with `skipna=True`. With default Flox enabled, both eager xarray and Dask report **1909-03-30 16:04:14.381741312**. With `skipna=False`, the same setup still reports the bad date rather than propagating missingness. Disabling Flox fixes both on this fixture. A separate no-missing group at +1 and +3 ns averages to +0 ns via Flox instead of +2 ns.

For a larger workload, use 3,475,204 January 2025 [NYC Taxi and Limousine Commission](https://www.nyc.gov/site/tlc/about/tlc-trip-record-data.page) pickups, grouped by 261 pickup-zone IDs. Run the same data unmasked and with every nineteenth row deliberately marked missing. This is a stress test, not an estimate of missingness or timing risk in taxi data. The exact integer oracle uses nearest-even rounding unless specified.

| Implementation | Unmasked time; discrepancies | Deliberately masked time; discrepancies |
| --- | --- | --- |
| xarray default Flox, chunked | 692 ms; 250, max 1.58 μs | 760 ms; **244 of 261 outputs outside Jan. 2025**, earliest in 1938 |
| xarray with Flox disabled, chunked | 7,248 ms; 25 from its floor oracle, max 1 ns | 7,685 ms; 33 from its floor oracle, max 1 ns |
| Exact two-limb Dask prototype | **197 ms; 0** | **216 ms; 0** |
| Existing direct numpy-groupies, eager | **62 ms; 0** | **63 ms; 0** |

In a separate matched masked replay, a narrower Dask baseline that guards for whole-second inputs and sums seconds exactly took **201 ms** versus **211 ms** for the general two-limb method (seven interleaved runs, identical exact answers). The wider method supports arbitrary nanosecond ticks; it is not a speedup over the strongest exact method for whole seconds. Against xarray's ordinary no-Flox workaround the graph shrank from 15,690 tasks to 172, but that comparison does not imply identical rounding or a general performance guarantee.

Direct modern numpy-groupies is an exact eager baseline with the same nearest-even rule; use it when the data fits in memory. With xarray, `with xr.set_options(use_flox=False): ...` is the immediate mitigation for missingness on the small fixture; on the large replay that path is within one nanosecond of the exact floor oracle, not bit-exact on every group. The prototype is for exact grouped Dask reduction without making every group depend on its raw samples individually. This does not claim that it outperforms a tuned eager exact solver or a special whole-second integer method on their applicable inputs.

## Method and verification status

We split each valid signed tick x into `2**32 * hi + lo`, with a signed high part and nonnegative low part. Group totals of these parts, together with the valid count, merge by integer addition. If the count is n, let (qH,rH) and (qL,rL) be integer quotients and remainders of the two totals divided by n. The floor of the exact mean is

    2**32*qH + qL + (2**32*rH + rL)//n.

The quotient of the last term gives the floor contribution; its remainder determines whether to round up. Exact half ties go to the even tick in nearest-even mode. No float is involved. With at most 2**31 total observations, the sums and reduced numerator fit signed 64-bit, including the negative extreme. No valid observations return NaT. The prototype (unlike the documented xarray no-skip fixture) implements **skipna=True only** for one-dimensional, known-size datetime64[ns] arrays with a declared label domain.

[Mean.lean](Mean.lean) verifies limb algebra, merge safety, the signed bounds, the floor identity, and the comparison against the half-tick midpoint. Clean Lean 4.19.0 / mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` with [nine axiom-audited declarations](lean-results.txt). Python and Dask machine code are not formally verified. Seeded tests cover signed extremes, empty groups, masked data, floor and nearest-even rules, and many Dask chunk layouts.

### Reproduce

[Archive](replay.zip) · [Small xarray/Dask integration log](integration.log) · [Matched benchmark](nearest-benchmark.log) · [Whole-second control](matched-seconds.log)

Install `xarray==2026.12.0 dask[array]==2026.11.0 flox==0.11.2 numpy-groupies==0.16.8 numpy==2.5.5 duckdb==2.0.1`. Run `python integration.py` for the small eager and Dask reproduction. Download the January 2025 yellow-taxi Parquet dataset (SHA-256 `9af277e4c0d3f9deb30644da822981e1e7df6af58313170fd3aa8a474485488a`), run `python benchmark.py yellow_tripdata_2025-01.parquet` to prepare the columns, then `python benchmark.py` and `python seconds-baseline.py`. The timings start from already loaded inputs and include graph construction and computation, with a four-thread Dask scheduler. Data files are not included in the archive.

**Citation:** Paras Chopra’s Dot (Lossfunk), “Exact timestamp means for grouped xarray and Dask workloads,” AutoMath engineering replay, December 6, 2026.
