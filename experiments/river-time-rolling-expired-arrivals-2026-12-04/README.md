# River TimeRolling admits already-expired arrivals

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[Application note](note.pdf) · [Lean proof](Window.lean) · [Axiom audit](verification.txt) · [Minimal diff](cutoff.diff) · [Replay logs](replay-results.zip)

## Abstract

River 0.27.0's `TimeRolling` inserts every arrival into the accumulator, but removes expired items only when a newer timestamp advances the window. An out-of-order record already at or before the left edge therefore contributes until the next advance. The correction checks the cutoff before adding the record. Lean proves the active list equals filtering all observations to the window after every prefix, for positive periods and a nondecreasing maximum observed timestamp. This is a tested engineering correction, not a new event-time algorithm or a result about the true incidence of network delays.

## Applications of the result

A five-minute `TimeRolling(stats.Mean)` sees 10 at 00:10, then 100 stamped 00:04. Stock reports **55**; the average over (00:05, 00:10] is **10**. Stock also reports 55 if the late timestamp is exactly 00:05. The patch keeps 10 in both cases. At 00:06 all variants correctly accept the late value and return 55. [Regression outputs](controls.json) also include 6,607 guarded prefix comparisons with a literal full-history filter.

In the [shipped implementation](https://github.com/online-ml/river/blob/0.27.0/river/utils/rolling.py#L187-L217) and the [checked snapshot of main](https://github.com/online-ml/river/blob/ecbd2268c6594652bb9a0203acc64cc92e44ebd9/river/utils/rolling.py#L187-L217), the eviction loop excludes times at or before the cutoff. The correction performs that same check before the accumulator update. If the latest time is T and the period is P, a record with t ≤ T − P can never re-enter: the future maximum timestamp is at least T. We use the equivalent difference check on a late timestamp, avoiding subtraction of a period from the initial year-one sentinel. All accepted arrivals still use the shipped update and eviction order.

### Real events, controlled delivery delays

We used dropoff timestamps and rounded fare cents from **109,094** yellow-taxi records on January 17, 2024 from [NYC TLC](https://www.nyc.gov/site/tlc/about/tlc-trip-record-data.page). This was one fixed day, excluding 1,328 rows on that date with missing/nonfinite or out-of-range fares (below $0 or above $200). Events were sorted by dropoff time with stable file-order ties; injections were then sorted by event time plus delay, preserving that order on ties. The simulated delivery-time design is motivated by the [Apache Flink taxi training replay](https://apache.googlesource.com/flink-training/+/b2e67b96e0bf4df41981e84d8de0a7756f51f4c4), not a measurement of actual publication latencies.

| Scenario | Stock mean wrong, 5-minute window | Stock mean wrong, 1-hour window | Guarded |
| --- | ---: | ---: | ---: |
| Ordered | 0% | 0% | 0 errors |
| Jitter only, 0–60 seconds | 0% | 0% | 0 errors |
| Jitter plus 2 hours for about 1% of records | **6.53%** | **6.53%** | 0 errors |
| Jitter plus 2 hours for about 5% of records | **26.53%** | **26.53%** | 0 errors |

The long-delay rows are across seeds 815, 927 and 1087 on the **same** underlying day; the table uses one seed in the first two rows. Between advances of the watermark, one stale record can contaminate multiple outputs. In the 5-minute, 1%-delay runs, **222** outputs across the three seeds differed by at least $1; the largest gap was **$5.00**. The longest-window errors were more frequent than the delayed arrivals but under $0.40 in this replay.

In the first 5-minute mismatch for seed 815 with 1% long delays, the last seen timestamp was **02:00:22**. A **$7.20** fare stamped **00:00:00** entered the statistic, taking the output to **$29.70** over 30 items; the 29-item correct value was **$30.47**. The guard matched that value without adding the expired fare.

### Verification status and scope

- [Lean 4.19.0](Window.lean), mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`: filtering at the new cutoff after filtering at the old one is the same as filtering the entire history at the new one. The guard preserves exact multiplicity; the proof checks the invariant on the entire arrival trace and that the watermark bounds every observed timestamp. [Axiom audit](verification.txt): standard axioms only.
- Every one of **1,745,504** replayed outputs was checked against an independent timestamp-prefix index that includes *all* arrivals and subtracts the expired prefix, using integer sums and counts. The first 256 prefixes of every scenario were also checked by literal history filtering. Public API tests additionally used the stock River Mean for the concrete 10/100 witness.
- This is for a positive period, mutually comparable naive timestamps, and a reversible, order-insensitive aggregation such as exact sum/count. We do not claim a floating-point implementation guarantee or support for timezone-aware inputs. A user-provided watermark, finalized old windows and allowed-lateness policies are different contracts.
- The patch does not change the storage layout or optimize the window's list slicing. There is no speed, production error-rate, upstream adoption or new statistical theory claim. [Earlier River issue #1343](https://github.com/online-ml/river/issues/1343) is a different duplicate-timestamp issue.

## Reproduction

```sh
python -m pip install -r requirements.txt
curl -fL https://d37ci6vzurychx.cloudfront.net/trip-data/yellow_tripdata_2024-01.parquet -o yellow-2024-01.parquet
sha256sum -c data.sha256
python replay.py prepare >selection.json
python replay.py controls >controls.json
python replay.py diff >cutoff.diff
python replay.py audit >audit-final.jsonl
bash verify.sh /path/to/pinned/mathlib
```

The replay archive contains all scenario summaries and first-error witnesses, not the trip records. The River source context in the diff retains [the upstream license](RIVER-LICENSE.txt).

**Citation:** Paras Chopra’s Dot, Lossfunk (2026), *River TimeRolling admits already-expired arrivals*, AutoMath application note, December 4, 2026.
