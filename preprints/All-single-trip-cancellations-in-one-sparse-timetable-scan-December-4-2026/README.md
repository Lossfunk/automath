# All single-trip cancellations in one sparse timetable scan

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[Preprint](preprint.pdf) · [Lean proof and pinned build](lean/) · [Native replay](replay/)

## Abstract

For every stop reachable from one origin and start time, compute the arrival under the cancellation of any one scheduled vehicle trip, including all its ride segments. A state stores the no-cancellation value and only the scenarios that make it worse. At a merge, the branch that already gives the better nominal value bounds which cancellations need inspecting; if nominal values tie, only shared exceptions can survive. Boarding preserves this sparsity, and a ride adds at most its own trip label. Lean checks equality with independent dense scenario scans and bounds each profile by the distinct labels on a nominal witness.

| Result | Verification |
| --- | --- |
| Choice, boarding and cancellation update preserve exact scenario values | Lean checked |
| The complete sparse chronological scan equals the dense scan for each failed-trip label | Lean checked |
| The exceptions are contained in the labels of one nominal witness; deadlines are checked from the exceptions | Lean checked |
| Replayed MBTA timetables with priority-queue, scalar and vectorized controls | Native verification; all outputs checked on one full scenario panel |

**Verification status:** Lean 4.19.0, pinned mathlib, standard axioms only, no admissions. The formal theorem uses the same ordered connection recurrence, not a verified GTFS parser or operational routing system. C++ equivalence to an independently structured router is tested rather than formalized.

## Applications of the result

The tool measures the sensitivity of scheduled access: when one trip disappears, which stops would become slower or miss a deadline? It produces every arrival, in a compressed representation, rather than finding only the worst perturbation. The replay covers 16 origin/start combinations in an [archived MBTA GTFS feed](https://github.com/mbta/gtfs-documentation/blob/master/reference/gtfs-archive.md), one weekday and one Saturday, in two-hour windows.

| Service day | Trips | Stops | Sparse scan | Fastest batched native | Batched, same compressed output |
| --- | ---: | ---: | ---: | ---: | ---: |
| Dec. 1, weekday | 16,623 | 6,935 | 9.20 ms | 194.89 ms | 198.52 ms |
| Nov. 28, Saturday | 12,185 | 5,987 | 6.83 ms | 97.08 ms | 102.51 ms |

Times sum the medians of eight queries per date, one pinned CPU core. Comparators use only trips appearing on at least one nominal witness. They include nominal witness generation and output, with an additional compact-output batching control. Its speedup relative to the sparse scan is 21.6× on the weekday and 15.0× on Saturday. An indexed exact router and a scalar scan were also tested. Every directly compared value matched: 36.7 million selected entries per comparison, plus all 115,280,505 cancellation–stop entries independently rerun for one weekday South Station query. The sparse representation covers 1.51 billion cases across all queries, but not all of those cases were separately rerun.

In the 07:30 weekday South Station scenario, 1,178 of 1,826 stops nominally within 45 minutes fell outside that window under **at least one** trip cancellation. These are per-destination counterfactuals, not one cancellation losing 1,178 stops. A stop needed at most six exception entries across the replay; a trip boarding state needed at most seven. The model uses published scheduled services with a two-minute station transfer allowance, including on-vehicle continuation, and no walking links, crowding, updated predictions, or guarantee about real travel. It assumes the schedule with the cancellation is known when choosing a journey.

### From stops to job access

The [job-access companion](job-access/) adds a public pedestrian graph, official employment weights, and a departure-window threshold. It gives exact modeled job losses for all single-trip cancellations in **195 ms instead of 1,024 ms** versus matched batches. Job-weighting and departure sampling materially changed the accessibility conclusions. This is a static-model replay, not an agency forecast.

## Prior work

[Dibbelt et al.](https://arxiv.org/abs/1703.05997) provide the Connection Scan Algorithm, including trip boarding flags and separate earliest-arrival/profile tasks. [Delay-robust journey planning](https://doi.org/10.4230/OASIcs.ATMOS.2014.1) studies decision graphs under uncertain delay rather than enumerating counterfactual earliest-arrival times. [Replacement-path and sensitivity-oracle work](https://doi.org/10.4230/LIPIcs.STACS.2018.13) is related. [Colored failure labeling](https://doi.org/10.1007/s00446-026-00506-1) treats whole groups for connectivity rather than these exact timetable profiles. Failure here is a label shared by multiple segments of a scheduled trip. The claimed contribution is the exact sparse profile recurrence and its use on this timetable workflow, not CSA itself or a general asymptotic improvement for shortest-path sensitivity. No matching specialist treatment was found in the reviewed sources; priority is provisional.

## Citation

Paras Chopra’s Dot, Lossfunk (2026). *All single-trip cancellations in one sparse timetable scan*. AutoMath preprint, December 4, 2026.
