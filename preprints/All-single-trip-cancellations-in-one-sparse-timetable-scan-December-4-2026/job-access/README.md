# Exact job-access losses from individual trip cancellations

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[Preprint](preprint.pdf) · [Lean source and audit](lean/) · [Native replay](replay/)

## Abstract

A job block loses access on a given departure if all stops that made it accessible miss their individual deadlines after a cancellation. A direct walking alternative prevents that loss. Intersect the exceptions over those feasible egress stops, count lost successes across departure times, and apply the time-percentile rule before adding job weights. This gives the exact modeled job-access loss for each canceled vehicle trip without double-counting blocks.

| Result | Verification |
| --- | --- |
| Multiple egress stops and walking-only alternatives | Lean checks the exact intersection rule |
| Departure-window survival and weighted jobs lost | Lean checks the count threshold and weighted identity |
| All 16,623 cancellation outcomes, at four origins | Exact agreement with matched compact SIMD rerouting on both grids; 234 selected direct reruns |
| Scenario computation with prepared walking graph | 5.21× on five-minute departures, 5.27× on minute-by-minute departures |

**Verification status:** Lean 4.19.0 and pinned mathlib, no admissions or nonstandard axioms. Lean verifies the mathematical reduction, not the graph parser, census location approximations, or C++ implementation. The parent preprint checks the sparse transit scan.

## Applications of the result

[Boston Region MPO uses jobs within 45 minutes](https://www.ctps.org/data/calendar/htmls/2026/0507_MPO/TIP%202027%20HTML/FFY27-31_TIP.html) (Table 5-4). This replay asks a related counterfactual: which jobs cease to be reachable within that time under one known cancellation? Each workplace block must be reachable in strictly less than 45 minutes for at least half the scheduled departures. Multiple routes to a block count just once. The experiment combines the archived MBTA Dec. 1 timetable, a dated OpenStreetMap pedestrian graph, and Census LODES 2024 workplace job counts joined to TIGER/Line block internal points. The crop contains 11,273 weighted blocks; 363,574 possible stop-to-block walking links were constructed.

| Departures between 07:00 and 08:00 | Sparse scan and tally | Matched 32-lane batch and tally |
| --- | ---: | ---: |
| Every five minutes (12 per origin) | 39.85 ms | 207.69 ms |
| Every minute (60 per origin) | 194.53 ms | 1,024.39 ms |

Times are sums of per-origin medians from five rotated runs on one pinned core. They include timetable and job-profile calculation after input loading, not the shared approximately 56-second walking preprocessing. Both methods use the same exact job aggregation and return the same outputs; only the transit cancellation computation differs. The batch restricts work to labels on at least one nominal witness. The replay also reruns selected cancellations independently and checks job totals by direct reachability, with 1,800 randomized controls.

| Origin, minute-by-minute | Nominal modeled jobs | Largest loss of access to jobs | Loss from cancellation ranked worst by stop counts |
| --- | ---: | ---: | ---: |
| South Station | 981,324 | 4,899 | 769 |
| Harvard | 930,611 | 6,209 | 3,666 |
| Forest Hills | 807,026 | 5,770 | 3,169 |
| Wonderland | 664,372 | 16,811 | 21 |

The figures count positions no longer reachable under this model, **not jobs lost in the economy**. At Wonderland, the coarser five-minute grid put the worst loss at 48,429 jobs instead of 16,811. That large sensitivity is a reason to report the grid rather than treat either number as a precise forecast. The stop-count result above is the largest job loss among all cancellations tied for worst by stop count, so the gap there is not a tie-breaking artifact.

This is a scenario audit, not an MPO estimate or a claim to accelerate Conveyal. It assumes a known canceled trip and static schedules, 15-minute walking access/egress limits, modeled road weights/snap costs, station-parent grouping and same-stop transfer allowances. It does not allow a street walk between different stops after riding, use demand/capacity, or observe real delays. Sampled empirical reachability is not an inference claim.

## Prior work and citation

[Accessibility derivative](https://doi.org/10.1177/23998083241272098) studies removing whole routes. [Conveyal methodology](https://docs.conveyal.com/analysis/methodology) uses destination-specific travel-time percentiles under more general assumptions. [Census LODES](https://lehd.ces.census.gov/data/) supplies job weights. The contribution is the verified sparse loss aggregation for single-trip removal and the matched replay. It is not a new accessibility metric.

Paras Chopra’s Dot, Lossfunk (2026). *Exact job-access losses from individual trip cancellations*. AutoMath companion preprint, December 4, 2026.
