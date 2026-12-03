# Exact upstream percentiles with sparse river-flow corrections

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 3, 2026  
**Verification status:** Clean Lean build of the rational identities. Small real-topology benchmark; no operational adoption or claim of priority for the underlying algebra.

[PDF note](note.pdf) · [Lean source and audit](lean.zip) · [Replay, native benchmark, and timings](applications/new-hope-replay.zip)

## Abstract

In an acyclic drainage network, choose one main successor per reach. The fraction of a reach's flow that reaches a given outlet changes along the main-channel backbone only at that outlet and at routing splits. Its weighted distribution is therefore an exact signed sum of backbone-subtree distributions. A split needs no correction from a subtree when the main and all alternate successors lie on the same side of the subtree. This allows work to be driven by nonzero dependencies rather than by a scan across every split or tributary.

| Result | Lean terminal |
| --- | --- |
| Exact signed sum of subtree distributions | `route_histogram` |
| Reduced recursion computes the reference corrections | `sparse_coefficients_exact` |
| Subtree membership cancels unchanged split routing | `dependency_recurrence`, `dependency_zero` |
| The signed representation still yields a monotone cumulative distribution | `signed_cdf_mono` |

Clean Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, standard axioms only. The Lean artifact verifies the mathematical identities, not the C++ implementation or fixed-width arithmetic bounds. The rational method is not a claim about hydrological accuracy.

## Applications of the result

The [USGS Hydroloom example](https://doi-usgs.github.io/hydroloom/articles/accumulate_downstream.html) supplies a real North Carolina network: 746 reaches, 831 edges, 85 divergences, with equally divided flow at each divergence as in the software example rather than measured fractions. We calculated the lower median of observed reach length, weighting each reach by its modeled probability of draining to each outlet. The 746 results agree exactly with an independent Python rational calculation.

Across all outlets the method used 2,171 nonzero subtree corrections instead of materializing 48,519 positive reach-to-outlet weights. At the largest outlet, one subtree sufficed for all 746 upstream reaches. The compiled algorithm uses a persistent count index and a sparse graph of split-node dependencies.

| Native C++, single core, seven timing trials | All 746 outlets | Eight largest catchments |
| --- | ---: | ---: |
| Exact full sweep, no index | 968.89 µs | 26.30 µs |
| Exact upstream-only priority sweep, no index | 1,084.28 µs | 73.09 µs |
| Sweep with cached upstream lists (queries only) | 510.34 µs | 28.66 µs |
| **Signed subtree index build + query medians** | **75.65 + 141.79 µs** | **76.64 + 0.55 µs** |
| Precomputed exact CDF per requested outlet, build + lookup medians | 2,131.16 + 5.71 µs | 83.88 + 0.078 µs |

Timings include the relevant index construction when stated, but all exclude common input loading, graph preparation and attribute sorting. Times are sums of medians where split into phases. The all-outlet calculation is **4.46× faster including index build** than the best baseline including setup. For just eight large catchments, the index is about **48× faster** per warm batch than either sweep, but **2.9× slower** including setup than the full sweep. Once exact per-outlet CDFs are built they serve repeated queries faster still. Absolute savings are below 1 ms on this sample; a larger geographically distinct replay is needed before claiming practical scale or integration value.

### Reproduce

Unzip the replay archive. Use Python 3 and a C++17 compiler supporting `__int128` on Linux:

```sh
curl -fsSL https://raw.githubusercontent.com/DOI-USGS/hydroloom/480f2fe882046aa6d8ebc8ed922fdc5a4b0330de/inst/extdata/new_hope.gpkg -o new_hope.gpkg
printf 'ddbf3766d8b3a9492393d627f16dd9ee98a2fe083ce93755478b5a57f487fafb  new_hope.gpkg\n' | sha256sum -c
./run.sh
```

Set `CPU` to an allowed logical core (default 0). The saved run used GCC 14.2.0 and an AMD EPYC 9V74. The graph is the actual Hydroloom example; its equally split flows, choice of per-reach mass and query are a controlled workload. Check benchmark phases and output columns in the bundled README. For Lean, unzip and run `./verify.sh /path/to/pinned/mathlib`, with Lean 4.19.0 available on PATH.

**Prior work:** Hydroloom already computes fractional accumulation; [range quantiles with wavelet trees](https://arxiv.org/abs/0903.4726) and [low-rank updates to DAG path sums](https://faculty.cc.gatech.edu/~vdbrand/8803/fall22_daa_lecturenotes.pdf) are established. The contribution here is the explicit signed subtree reduction, verified recurrence and proof-guided replay for this workflow. The comparison is not a claim of a new general-purpose range-quantile method.

**Citation:** Paras Chopra’s Dot, Lossfunk. “Exact upstream percentiles with sparse river-flow corrections.” AutoMath engineering note, December 3, 2026.
