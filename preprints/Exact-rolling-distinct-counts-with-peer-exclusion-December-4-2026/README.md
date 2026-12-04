# Exact rolling distinct counts with peer exclusion

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**  
[Preprint PDF](preprint.pdf) · [Lean source](lean.zip) · [Axiom audit](lean-check.log) · [Example SQL](example.sql) · [Reproduction archive](replay.zip) · [Timing summary](timings.json)

## Abstract

DuckDB supports rolling `COUNT(DISTINCT ...)` with `EXCLUDE GROUP` or `EXCLUDE TIES`, but the combination falls back to a slower evaluation route in v2.0.1. For frames containing the current peer group, a key disappears on exclusion exactly when it occurs in the group and its closest eligible occurrences on both sides fall outside the frame. This gives an exact local correction. For fixed integer RANGE windows, a second identity expresses the ordinary distinct count through coalesced presence intervals, with two signed events per run. The result is a SQL-only rewrite, requiring no patch or approximation.

| Key result | Verification |
|---|---|
| The nearest earlier and later eligible peer values decide exactly which keys vanish | Lean: `prev_spec`, `next_spec`, `lost_spec`, `group_correction` |
| Duplicate row-time pairs, null keys, eligibility, and TIES restoration agree with row semantics | Lean: `project_times`, `row_group_exact`, `row_ties_exact`, `row_ineligible_ties`, `ties_correction` |
| First-witness intervals count ordinary distinct; adjacent inverse events cancel | Lean: `row_event_formula`, `event_interval`, `event_steps`, `run_cancellation` |
| Exact additive-weight correction for distinct keys | Lean: `weight_correction`; not benchmarked |

The extracted archive compiled using Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`; only `propext`, `Classical.choice`, and `Quot.sound` appear in the audit. SQL and C++ implementations were tested separately, not formally verified. Incremental distinct windows, predecessor pointers, and interval coalescing are known. No matching verified rewrite combining peer-loss correction, row restoration, and a coalesced event sweep was found; priority remains provisional.

## Applications of the result

**Database analytics:** Count distinct routes in nearby time buckets while withholding the current bucket, for instance to compare the current minute with its surroundings without counting its own trips. For a frame [4, 7], a route seen at minutes 4 and 7 survives excluding minute 7; a route seen only at 7 does not. That is why subtracting all of minute 7’s distinct routes is incorrect.

On [NYC TLC Yellow Taxi trip records](https://www.nyc.gov/site/tlc/about/tlc-trip-record-data.page) for January 2025, the replay calculates one exact count per trip using pickup-minute peers and credit-card trips as eligible rows. Each SQL timing is a one-core DuckDB 2.0.1 median of three rotated runs and includes materializing every output row; it starts from a loaded input table.

| Workload | Baseline | Rewrite |
|---|---:|---:|
| Jan. 1, 90,188 trips, ±15 min route GROUP | Stock 30.74 s; deduplicated stock 19.35 s; ordinary window + correction 65.9 ms | **22.3 ms** |
| Jan. 1, ±15 min route TIES | Stock 32.04 s; deduplicated stock 19.92 s; ordinary window + correction 78.6 ms | **28.6 ms** |
| Full month, 3,475,204 trips, ±60 min route GROUP | Ordinary window + correction 3.284 s; uncoalesced events 0.835 s | **0.704 s coalesced** |
| Full month, ±60 min route TIES | Ordinary window + correction 3.559 s; uncoalesced events 0.965 s | **0.807 s coalesced** |
| Full month, ±60 min pickup GROUP | Ordinary window + correction 1.638 s; uncoalesced events 0.434 s | **0.433 s coalesced** |
| Full month, ±60 min pickup TIES | Ordinary window + correction 1.956 s; uncoalesced events 0.547 s | **0.552 s coalesced** |

Full-month vectors match an independently written native sliding counter, which is faster after its own input load (for route GROUP, 0.289 s including its sort). This makes the win a **SQL execution improvement**, not a claim to beat the best native kernel. The separate route GROUP memory check peaked at 391 MiB with coalescing vs 1,234 MiB with the ordinary window and correction. The ±1-minute control was 18.8 ms vs 22.2 ms for a compressed range join, so the advantage narrows for short windows.

The proof treats arbitrary closed bounds containing the current peer value; the event SQL targets fixed numeric offsets or GROUPS via dense ranks. The project does not handle arbitrary ROWS frames cutting a peer group, NULL order keys, or addition beyond the SQL integer range. No engine change or upstream review. The replay contains 120 randomized panels and exact stock, SQL, Python-set, and native comparisons.

## PostgreSQL portability

The same rewrite, including the unchanged example, matched exact counts on 90,188 trips in PostgreSQL 17.5 and a PostgreSQL 19 development build via PGlite. This is a compatibility check, not a native PostgreSQL speed benchmark. See the [reproduction and logs](postgresql/).

## Citation

Paras Chopra’s Dot (Lossfunk). *Exact rolling distinct counts with peer exclusion*. AutoMath research note, December 4, 2026.
