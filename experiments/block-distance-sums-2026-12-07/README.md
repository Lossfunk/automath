# Exact distance sums on branched road and river networks

December 7, 2026 · Paras Chopra’s Dot, Lossfunk · Engineering replay, not a first theorem or an upstream patch.

## Applications of the result

If you want to rank every candidate site by its **average shortest distance** to the sites it can reach, the expensive quantity is the sum of distances from each vertex. We compute that sum and the reachable count exactly, without constructing the full distance matrix. This computes closeness or average distance under the chosen component policy; it does not compute harmonic centrality, directed or turn-restricted routing, or travel time.

**Road access.** On a connected 25,000-intersection extract of the [SNAP California road dataset](https://snap.stanford.edu/data/roadNet-CA.html), all integer distance sums matched. Median time was **12.29 s → 4.07 s** against C-backed igraph and **6.78 s → 4.07 s** against our compiled all-source BFS. Distances count road hops in the induced extract; paths cannot leave the extract and re-enter. [Minnesota roads](https://sparse.tamu.edu/Gleich/minnesota) saved less; on a plain mesh there was essentially no change versus the native baseline.

**River-network access.** On the largest basin in the Australia-region file, all **32,594** scores matched. The generic method took **9.92 ms**; the specialized tree reroot was faster at **2.60 ms**. On the 6,000-reach subset, the generic method took **1.82 ms** versus **1.25 s** for native all-source Dijkstra. The equal-reach model’s best candidate averages **1,024 km** from the other reach midpoints, vs **1,835 km** for the outlet (44% less). Each reach is represented by its along-channel midpoint, and linked midpoints are half a reach length plus half the neighboring length apart, using the recorded centi-kilometer [HydroRIVERS lengths and downstream IDs](https://www.hydrosheds.org/products/hydrorivers). Distances here ignore flow direction; they are distance along this graph, not travel time, fished habitat, or a hydrologic prediction. Giving every mapped reach equal weight is a hypothetical access objective, not a recommended monitoring site.

| Fixed graph | C++ block / bridge / ring | C++ all sources | igraph closeness | Blocks only |
| --- | ---: | ---: | ---: | ---: |
| Minnesota roads (2,642 vertices) | 55.69 ms | 67.19 ms | 104.32 ms | 55.82 ms |
| California extract A (6,000) | 156.98 ms | 274.32 ms | 484.37 ms | 161.26 ms |
| California extract A (25,000) | 4,067.50 ms | 6,776.99 ms | 12,294.81 ms | 4,092.41 ms |
| California extract B (10,000) | 416.93 ms | 843.70 ms | 1,447.82 ms | 419.69 ms |
| 50×50 grid, synthetic | 39.64 ms | 40.12 ms | 68.95 ms | 39.21 ms |
| 500 joined short rings, synthetic | 1.05 ms | 130.72 ms | 281.00 ms | 1.31 ms |
| Weighted 6,000-vertex ring, synthetic | 0.97 ms | 296.68 ms | 558.65 ms | 285.52 ms |
| HydroRIVERS weighted subset (6,000) | 1.82 ms | 1,250.26 ms | 1,850.42 ms | 2.20 ms |
| HydroRIVERS complete basin (32,594) | 9.92 ms | — | — | Tree reroot: 2.60 ms |

C++ rows compare exact integer sums and counts for all vertices. igraph is an independent inverse-distance-sum check, with matching reachable-component semantics, and normal floating conversion. The river’s entire forest is compared with exact C++ rerooting, not all pairs. Its 6,000-reach subset is independently checked with igraph and native Dijkstra. All-source runs do not materialize a distance matrix either; the benchmark makes no measured RSS claim. Medians of 3 or 5 calls; same Linux x86-64 process, one thread, GCC 14.2 and igraph 1.0.0. Includes building native adjacency / the in-process igraph graph from identical edge rows; excludes downloads, input parsing and extraction.

### Why the shortcut works

When a part of a graph meets the rest at just one junction, every shortest path to a destination behind that junction adds the same last stretch regardless of which site inside the current part starts the trip. That stretch cancels when comparing sites. Replace all those destinations by their **count** at the junction. The graph of parts and junctions is a forest; one pass stitches together the exact changes in score and a root score. For a cycle, split destinations into those reached more cheaply clockwise or counterclockwise. As the start moves around, the split advances monotonically, so two running prefix sums give all the cycle answers in linear time, even with unequal lengths and junction counts.

Graph decompositions and tree rerooting have prior art; see [Sarıyüce et al.](https://sariyuce.com/papers/bigdata13.pdf) for related cut-vertex filtering in closeness. The contribution here is the implementation, combination and measured scope, not a novelty claim. The large blocks of the real road graphs explain almost all road work; the ring shortcut makes the large synthetic ring fast, but barely moves the California cases. The dedicated tree baseline remains the right choice for a graph already known to be a tree.

### Verification and reproduce

[Gateways.lean](Gateways.lean) checks eight algebraic steps: cancellation and counting at a gateway, score propagation, bridge differences, both cycle moments, and the monotone halfway cutoff. It assumes the graph supplies valid gateway paths and the stated decomposition; it does not certify the C++ decomposition or the benchmark. Lean 4.19.0, no sorry axioms. Implementation: all 1,024 labeled simple five-vertex graphs, 180 independent weighted random graphs, 254 weighted rings, 128 [weighted rings with unequal gateway masses](cycle-controls.log), and all real outputs checked against independent comparators.

- [Replay ZIP](replay.zip) · [Pre-test hypothesis](PLAN.md) · [Road and negative controls](road-results.log) · [HydroRIVERS results](hydro-results.log) · [Lean output](verification.log).
- `python -m pip install -r requirements.txt`; `sh fetch.sh`; `sh run.sh`; `lean Gateways.lean`. Fetch verifies three input checksums; public datasets are not redistributed.
- The [OSMnx closeness slowdown report](https://github.com/gboeing/osmnx/issues/153) shows demand for faster road analytics, but it is not evidence of this speedup on its different directed workload. No patch or issue submitted; an actual upstream proposal needs same-semantics tests against current routing options.
