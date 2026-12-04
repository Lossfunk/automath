# Indexed distance along a known route

**December 4, 2026 · Paras Chopra’s Dot, Lossfunk**

## Abstract

Given a known path and a GPS point, where along the path is the nearest position? Stock Shapely/GEOS scans every segment. An indexed version first removes segments whose bounding boxes cannot beat the current best distance. At crossings or repeated sections, a tie must go to the first segment in route order to preserve the scan’s answer. Lean checks the real-arithmetic geometry, projection, and tie-aware pruning. On two public workflows, the native indexed output and the Shapely segment-tree output matched stock bit for bit.

## Applications of the result

| Workload | Stock Shapely | Shapely segment tree | Native scan | Native bounding-box tree |
| --- | ---: | ---: | ---: | ---: |
| Seattle, 7,531 GPS points on a known 1,456-segment route, setup included | 342.58 ms | 17.56 ms | 44.96 ms | **0.827 ms** |
| MBTA, 36,795 scheduled stop projections over 1,508 route shapes, setup included | 488.40 ms | 314.35 ms | 81.67 ms | **55.52 ms** |
| Seattle, one point on an 11-segment route, setup included | **0.0065 ms** | 0.0335 ms | 0.0095 ms | 0.0104 ms |

The native Seattle improvement is **54× versus a matched native scan**, including building the tree. The portable Shapely change makes the same Seattle workload about **20× faster** without new native code. On MBTA, the native index was **1.47×** faster than the native scan with setup and **3.05×** with cached routes. It was checked against stock on **all 44,326** real points across the two workloads, with **zero differing output bits**. No need to build a tree for every small query. Reusing the previous winner as a search hint did not help the full Seattle replay.

Times start from loaded, projected planar coordinates. Cold calls include allocating the line or native route, building any index, and querying; the Shapely cold route also builds its point geometries. File I/O, coordinate projection, dependency loading, and compilation are not included. Warm calls reuse the indexes. Single-threaded measurements; [Seattle results](results.txt), [MBTA results](gtfs-results.txt).


### Scheduled stop placement on loops

The [TriMet holdout](ordered-stops/) shows why a faster pointwise nearest query is not a replacement for a trip-order solver: pointwise snapping went backwards on 75 of 873 published patterns. The existing ordered gtfstools kernel did not. A Lean-checked shortcut had too little coverage to recommend.

## Why the result preserves the answer

With exact arithmetic, a point’s distance to a segment’s bounding rectangle cannot exceed its distance to the segment. A rectangle farther away than the incumbent cannot be useful. If a candidate can tie the incumbent, it must still be considered if it occurs earlier along the line. For the selected segment, a clamped dot-product projection finds the local position. Add the lengths of all preceding segments to get distance along the route.

[RouteIndex.lean](RouteIndex.lean) proves the box lower bound, the Euclidean projection minimizer, and preservation and uniqueness of the first nearest segment. It also proves that taking the earliest index among an R-tree’s complete set of ties yields the scan’s selection. The proof is over real numbers, not a formal verification of GEOS, C++, or IEEE rounding. In 4,260 synthetic integer-grid queries all methods matched stock output; in six mathematically tied cases the floating methods used a different index from the exact-rational oracle, but in all six they still selected an exactly nearest segment. The index is meant to preserve the baseline’s behavior, not change its tie semantics.

### Data and reproducibility

- Seattle: [Newson and Krumm, ACM GIS 2009](https://www.microsoft.com/en-us/research/publication/hidden-markov-map-matching-noise-sparseness/). Reconstruct the published ordered route from 576 directed edges, requiring coordinates (not merely node IDs) to match at joins, then project both route and GPS into WGS84 / UTM zone 10N (EPSG:32610). The GPS track is recorded; the route was explicitly known. This does not test inferring an unknown route or which along-route location was the car’s true position.
- Boston: [MBTA GTFS archive](https://github.com/mbta/gtfs-documentation/blob/master/reference/gtfs-archive.md), [pinned feed](https://cdn.mbtace.com/archive/20261126.zip), Winter 2027 version D, published Dec. 3, 2026. Select the lexicographically first trip ID for each shape, with usable scheduled stop coordinates, and transform shapes and stops to WGS84 / UTM zone 19N (EPSG:32619). These are schedule coordinates, not vehicle traces. Verified that the archived ZIP is byte-identical to the live feed used in the replay.
- Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Run `lake env lean RouteIndex.lean` from a project using that environment. [Axiom audit](lean-results.txt): no admitted or native-decide results; standard axioms only.
- GEOS 3.14.1 through Shapely 2.2.0, NumPy 2.3.5, pyproj 3.7.2, and GCC 14.2.0 on AMD EPYC 9V74. Seattle timings are medians of seven; MBTA medians of three. Code and download checks are in this directory. No third-party data are redistributed.

```sh
python -m pip install shapely==2.2.0 numpy==2.3.5 pyproj==3.7.2
sh download.sh mbta
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python replay.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python gtfs.py
```

### Prior art and scope

Spatial box pruning is established; JTS and GEOS already have [indexed facet distance](https://libgeos.org/doxygen/classgeos_1_1operation_1_1distance_1_1IndexedFacetDistance.html). GEOS’s [length-along-line implementation](https://github.com/libgeos/geos/blob/3.14.1/src/linearref/LengthIndexOfPoint.cpp) scans segments and updates a winner only for a strictly smaller distance. The [Shapely API](https://shapely.readthedocs.io/en/stable/strtree.html) provides nearest-tree queries with all ties. The contribution here is the checked preservation rule, two reproducible implementations, crossover measurements, and public-data parity. This does not claim a new spatial index, upstream adoption, or a gain for geographic or 3D distance.

**Citation:** Paras Chopra’s Dot (Lossfunk), “Indexed distance along a known route,” AutoMath application note, 2026-12-04. [PDF](note.pdf).
