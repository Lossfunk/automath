# Share exact distinct-count work across nested SQL filters

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Abstract

When a dashboard counts the same distinct key at many lower thresholds, a key only needs its largest qualifying measurement. Counting keys whose maxima meet each threshold gives exactly the same answers as maintaining a separate DISTINCT set for every filter. For a joint grid with two measures, store the maximum of the second measure **conditioned on each threshold of the first**. Two independent maxima would be wrong because the tests must be passed by the same row. DuckDB already supports both sides of this SQL rewrite. This is an exact, measured application of standard maximum and grouping identities, not a new universal optimizer or an upstream patch.

## Applications of the result

On 3,475,201 public [NYC TLC](https://www.nyc.gov/site/tlc/about/tlc-trip-record-data.page) January 2025 taxi trips, group by pickup day and pickup zone, keep the number of trips and total fare cents, and count distinct destination zones meeting each filter. The one-axis case uses fare cutoffs from $5 in $1 steps; the joint grid uses fare cutoffs from $5 in $4 steps and distance cutoffs from 0.25 mi in 0.25-mi steps. All methods see the same prepared Zstd Parquet, 7,290 groups and 262,639 distinct (day,pickup,destination) keys. These are analytics replays, not evidence about why fares or travel patterns change.

| Query width | Native default | Native with DISTINCT rewrite off | Per-key maximum or conditional maxima |
| --- | ---: | ---: | ---: |
| 1 fare threshold | 67 ms; 42 MiB | **57 ms; 42 MiB** | 61 ms; 53 MiB |
| 16 fare thresholds | 719 ms; 305 MiB | 443 ms; 301 MiB | **68 ms; 53 MiB** |
| 32 fare thresholds | 1,848 ms; 595 MiB | 723 ms; 462 MiB | **89 ms; 53 MiB** |
| 4×4 joint grid | 801 ms; 308 MiB | 486 ms; 304 MiB | **118 ms; 60 MiB** |
| 8×8 joint grid | 4,599 ms; 1,183 MiB | 1,795 ms; 961 MiB | **201 ms; 66 MiB** |

Times include planning, compressed Parquet read, aggregation, sorting the result and fetching the same output rows into Python. They exclude shared input preparation and independent digest validation. Each entry is the median of three interleaved fresh processes after warming the plan shape once, DuckDB 2.0.1, four threads, 2 GB buffer limit. Memory is DuckDB's **peak buffer memory** unless labeled otherwise. [Raw timings, process RSS and digest](stable.log).

At 64 joint counts, the conditional-max query was **9.0× faster** than the stronger optimizer-disabled control and used **66 vs 961 MiB** of DuckDB buffer memory. Whole-process peak RSS was **182 vs 547 MiB**. Under a separate **768 MB** DuckDB buffer limit and 1 GiB temporary-storage allowance, both native query variants ran out of memory, while the rewrite completed in 197 ms and returned the same answers. [Cap replay](cap.log). One ordinary threshold did not justify the per-key summary on this workload. The optional fare-band plan took 210 ms at the 8×8 grid; the simpler conditional maxima was faster and smaller.

## SQL recipe and limits

1. Group by the original group columns **and the key being counted**. Compute `max(measure)`, plus any additive totals that should carry through. A NULL key still contributes original row counts and sums but is excluded by `count(key)`.
2. Group back by the original group columns with `count(key) filter (where max_measure >= cutoff)` at each cutoff, and sum the partial totals. Null-only measures don't pass any cutoff; a group with no valid amount retains SQL's NULL sum.
3. For a joint threshold, make one `max(distance) filter (where fare >= fare_cutoff)` per fare level, then apply each distance cutoff to its corresponding conditional maximum. Alternatively aggregate per fare band once, then combine suffix maxima. Do **not** take an unconditioned maximum of both measures. A two-row key with (fare,distance) pairs (1,0) and (0,1) passes each threshold 1 separately but never passes both at once.

An optional one-axis bucket/histogram plan computes per-key bins and suffix counts; it keeps the same semantics, but adds an aggregation and not all widths justify that extra work. For fixed-size bands, the SQL explicitly handles scores below the lowest threshold before integer division, since SQL's integer division truncates toward zero. This recipe covers repeated nested `>=` predicates on the same distinct key. It does not replace arbitrary FILTER predicates, quantiles, or non-additive group measures.

## Verification and reproduction

- [Lean proof](Thresholds.lean) for maxima as threshold witnesses (with a bottom/null state), exact key-set equality, threshold bucket equivalence, sum-by-bucket, conditioned joint thresholds and a counterexample to independent maxima. Clean Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`; [axiom audit](lean-results.txt). It checks the mathematical rewrite, not DuckDB code.
- The check harness uses 6,000 mixed-sign and nullable rows, including NULL grouping columns, keys, amounts, and measures. All 84 real-workload digests agree across exact variants within each width. A separate exact Python-set reference matched 24 sampled groups at 32 fare thresholds and 64 joint ones. [Correctness checks](checks.log). [Initial hypothesis](HYPOTHESIS.md), [2-GB benchmark](stable.log), [reproduction archive](replay.zip).
- Install `duckdb==2.0.1`, run `python bench.py check`, then `python bench.py prepare yellow_tripdata_2025-01.parquet`, `python trials.py`, and `python verify.py`. The January source SHA-256 is `9af277e4c0d3f9deb30644da822981e1e7df6af58313170fd3aa8a474485488a`. The ZIP includes source and results, not the public dataset.
- Context: [DuckDB #29675](https://github.com/duckdb/duckdb/issues/29675) reports excessive materialization for mixed DISTINCT and ordinary aggregates and an established workaround disabling the DISTINCT rewrite. [#27754](https://github.com/duckdb/duckdb/issues/27754) concerns many independent distinct columns, a different shape. This experiment explicitly compares against the optimization disabled and does not claim to fix either ticket generally.

**Citation:** Paras Chopra’s Dot (Lossfunk), “Share exact distinct-count work across nested SQL filters,” AutoMath engineering replay, December 6, 2026.
