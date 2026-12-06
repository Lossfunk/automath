# Largest-overlap crop labels on a 10 m grid

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Applications of the result

[Rasterio discussion #3100](https://github.com/rasterio/rasterio/discussions/3100) asks how to label Sentinel-2 cells by the polygon occupying the largest area. A center burn answers a different question. In the included one-cell example, the center is in a narrow strip occupying only 10% of the cell; another polygon occupying 46% wins by area.

We replayed this task using 154 valid polygons from the official [PDOK BRP 2025 crop parcels](https://www.pdok.nl/-/brp-gewaspercelen-2025-definitief), EPSG:28992 (Dutch RD New), over a 2.5 × 3 km window. In each cell choose the parcel with the **largest positive intersection area**, then copy its crop code. This is not the sum of all parcels of a particular crop, and uncovered background is not a candidate. A parcel tie within 1e-8 of pixel fraction uses the lowest input ordinal. Default center and subpixel painters use the same priority for overlapping point samples, which is not equivalent to comparing independent polygon coverage if polygons overlap.

| Method on the 75,000-cell 10 m grid | Time, approximate median | Crop-code differences vs area method |
| --- | ---: | ---: |
| Rasterio center burn | 6 ms | **1,287**, including 39 where both label a crop but disagree on which |
| 2 × 2 samples per pixel | 14 ms | 466 |
| 4 × 4 samples per pixel | 33 ms | 189 |
| 8 × 8 samples per pixel | 114 ms | 91 |
| **Existing exactextract coverage + vectorized area winner** | **30 ms** | Reference |
| AutoMath boundary-only Rasterio/GEOS prototype | 297 ms | 0 |

One 5 m warm replay over the same area put exactextract at roughly 40 ms and 8 × 8 sampling at roughly 450 ms, with 272 crop-code differences. The shifted 10 m grid retained the benefit; the 20 m grid makes 8 × 8 sampling about as fast as coverage. These are one public tile and artificial grid alignments, not estimates for all cropland or a report on the original poster’s 150,000 parcels. Sensors may use a different ground-truth policy for partly covered pixels.

## What to use

Use exactextract’s existing [cell ID and coverage operations](https://isciences.github.io/exactextract/operations.html), then group by cell ID and choose the feature with maximum coverage. The replay uses two vectorized passes for deterministic tolerance ties. It assigns categories by **covered area**, not by point sampling. Coverage is computed in finite precision; this is not an exact-arithmetic implementation and values close to cutoff/tie tolerances can differ between geometry engines. Independent Shapely/GEOS intersections agreed at 1,200 sampled positions. All four complete grids also matched the independent boundary prototype (468,201 pixels in total).

The boundary-only prototype rests on a simple observation: if no polygon boundary meets the interior of a connected square, that parcel is either everywhere or nowhere inside the square. Away from boundaries, its coverage is therefore 0% or 100%, and center burn suffices with the correct tie priority. [Boundary.lean](Boundary.lean) checks the coverage and tie argument assuming constant cell membership; it does not verify boundary rasterization or numerical robustness. The prototype still spent much more time intersecting complex polygons at the boundary. **No speed patch recommended.** The useful contribution is a runnable answer to the existing discussion with a realistic comparison, not a new algorithm or a Rasterio bug.

## Reproduce

1. Unzip [reproduce.zip](reproduce.zip) and run `python -m pip install -r requirements.txt`.
2. Run `python one_cell.py` and `python replay.py --write-tif`. The latter writes an example labeled GeoTIFF and prints the fixtures and times. Each comparator includes work from preloaded polygons through materialized label output; common file reading and optional GeoTIFF writing are outside the timers. Medians from seven interleaved runs; three for boundary hybrid; host AMD EPYC 9V74, Python 3.12.16.
3. `lean Boundary.lean` with Lean 4.19.0 checks two declarations; see [lean-results.txt](lean-results.txt).

The bundled WFS snapshot is from PDOK/RVO 2025 (154 parcels; SHA-256 checked by the replay; [public-domain metadata](https://api.pdok.nl/rvo/gewaspercelen/ogc/v1?f=html&lang=en)). No public message or patch was submitted.
