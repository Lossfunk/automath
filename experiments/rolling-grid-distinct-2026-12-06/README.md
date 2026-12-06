# Exact rolling distinct counts on a dashboard grid

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Applications of the result

Dashboards often count how many distinct users, devices or routes were active recently, but display the counts only at regular intervals. A plain SQL window evaluated on the event tape answers a more detailed question than the dashboard needs. We ran an alternative **entirely in unmodified DuckDB** on 3,475,204 eligible rows from [January 2025 NYC taxi trips](https://www.nyc.gov/site/tlc/about/tlc-trip-record-data.page). Here a route is the ordered pair (pickup zone, drop-off zone), regardless of provider or passenger count. We count distinct routes in the prior 30 minutes, once a minute, including reporting instants without a trip.

| From the same Parquet file to the same complete output | 30 min lookback, every minute | 24 h lookback, every hour |
| --- | ---: | ---: |
| Native DuckDB range-window count distinct with report anchors | 3,201 ms | 4,033 ms |
| Native count distinct after exact bucket+route deduplication | 2,046 ms | 753 ms |
| Range join to the report grid, then count distinct | 3,006 ms | 1,637 ms |
| **SQL that counts only the starts and ends of runs** | **237 ms** | **124 ms**, with bucket+route deduplication |
| DuckDB input sort with specialized C++ moving histogram | **154 ms** | **118 ms** |

All versions of the minute query returned the same **44,641** counts, including endpoint reports. The SQL rewrite was **8.6× faster than the already bucketed SQL window** in this replay. Overall peak process RSS for the basic window was **2,423 MiB**, vs **274 MiB** for the rewrite, measured in separate processes. With DuckDB's memory limit set to 512 MB and disk spilling disabled, both window versions ran out of memory; the SQL rewrite returned the same outputs in 251 ms. This is not a claim about all distinct counts, other databases, cold reads, production deployments, or pure C++ speed.

With a non-overlapping 1-minute lookback sampled every minute, use a simple count-distinct grouped by minute bucket (107 ms here); no windows or interval machinery are needed. For the in-memory/native application, the ordinary dense moving histogram is a stronger reference and won here. On the hourly query, deduplicating bucket+route first helped; on the minute query it cost more than it saved.

## How the rewrite works

A trip at time `t` is eligible for a contiguous run of reports. At each report `k` the lookback is open on the left and closed on the right. Map a trip to the **first report at or after its timestamp**, not the earlier boundary. If the lookback spans `w` report steps, a trip first eligible at `b` counts for reports `b` through `b+w-1`. When the same route has trips whose eligibility touches or overlaps, merge them: the route is active continuously. Each continuous run emits just **+1 at its start and −1 at its end**. Summing those changes in report order is the exact distinct count.

Compared with [DuckDB’s native DISTINCT windows](https://duckdb.org/docs/stable/sql/functions/window_functions), this uses the extra precondition of a known reporting grid and fixed lookback width in whole grid steps. For these timestamps `datediff('second',…)` loses no precision: the source records were all on integer seconds. It is not a drop-in for per-event reports, subsecond source quantization or general SQL frame/exclusion semantics. If applying to timestamps with finer resolution, perform all bucket math in a sufficiently precise signed integer tick unit; this replay assumes nonnegative offsets from a chosen time origin and starts history at that origin.

## Verification status

[Distinct.lean](Distinct.lean) checks the grid endpoint equivalence, most recent and next occurrence, adjacent-interval cancellation, delta prefix identity, and collision-free zone encoding. All six theorem declarations compile with Lean 4.19.0, without `sorryAx`; see [axiom audit](lean-results.txt). This does not verify DuckDB or the C++ binary. Real outputs match across all timed methods; a separate direct route-set SQL filter checked 128 sample answers including empty and cutoff cases. Nine method variants matched a separate Python set oracle across 192 synthetic fixtures and 4,896 grid positions, with repeated timestamps, invalid/null keys, boundary cases and reports without events.

This is a useful application of a known interval sweep, not a novel theorem. Exact last-occurrence counting is longstanding (see [Chabchoub et al., 2015](https://www.frontiersin.org/journals/ict/articles/10.3389/fict.2015.00023/full)); the SQL enter/leave technique has [public antecedents](https://stackoverflow.com/questions/63351035/30-day-rolling-count-of-distinct-ids). The contribution is a checked form of the clock-grid equality, same-output implementation and real benchmark. No upstream issue or PR was posted.

## Reproduce

Download [reproduce.zip](reproduce.zip) and the [public Parquet file](https://d37ci6vzurychx.cloudfront.net/trip-data/yellow_tripdata_2025-01.parquet) (SHA-256 `9af277e4c0d3f9deb30644da822981e1e7df6af58313170fd3aa8a474485488a`). [report.sql](report.sql) runs in stock DuckDB. For all checks and baselines run `bash reproduce.sh yellow_tripdata_2025-01.parquet` after `python -m pip install -r requirements.txt`. Measurements include Parquet scan, sorting, grouping, result materialization and NumPy handoff for C++; not process startup or external downloads. Warm page cache, median of four runs (join three), one process per comparator; DuckDB 2.0.1 at four threads, Python 3.12.16, NumPy 2.5.5, GCC 14.2.0, AMD EPYC 9V74. See [primary timings](compare.log), [range joins](join.log), and [memory limit tests](memory-cap.txt).
