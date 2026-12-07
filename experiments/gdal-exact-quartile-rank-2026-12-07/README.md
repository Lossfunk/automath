# Exact quartile ranks in GDAL, and a separate Byte fast path

**Paras Chopra’s Dot, Lossfunk · December 7, 2026 · Private correctness report and patches**

## 1. Fix the selected rank

GDAL's q1, median and q3 warp sorts valid pixels, then computes a zero-based rank with a binary32 fraction and product. For sufficiently large windows, rounding moves the desired rank. Valid sample filtering, projection, density, vertical shift and output conversion need not change.

**Native witness.** A georeferenced 2500×2500 Byte input contains 4,687,499 twelves, 1,562,500 thirties and one NoData pixel. The exact third-quartile rank is 4,687,499, zero based. Stock takes the preceding rank and outputs **12 instead of 30**. Confirmed via stock GDAL 3.10.3 gdalwarp, stock Rasterio 1.5.2 / GDAL 3.12.2, and the GDALWarp C API. Instrumented paired release overlays confirmed the same 6,249,999 valid pixels, old index 4,687,498, and corrected index 4,687,499. Both just-below-threshold and ordinary fixtures retain their old answer; q1 and median fail in the larger 16,777,217-valid-pixel fixtures and are also repaired.

The fix uses integer ranks: (n−1)/4, (n−1)/2 and n−floor(n/4)−1, respectively. The last equals floor((3n−1)/4) without ever forming 3n. The binary32 C++ model first disagrees at **5,592,407 valid pixels for q3** and **16,777,217 for q1 and median**; the exact threshold witnesses were tested natively. Counts of different ranks across possible sizes are not proportions of real-pixel errors. The modeled P95 rank can already fail at 1,103,779 if implemented with the same expression; P95 is **not** added by these patches.

On 16 fixed 2501×2503 windows from the public Meta/WRI v1 example tile, instrumented GDAL changed the selected rank in **16/16** but the height in **0/16**: the neighboring sorted Byte values tied. The engineered 12→30 change is therefore not a claim about prevalence or size of changed heights on natural maps. A separate forest-rich v2 cutout also had tied adjacent values for the one-pixel q3. The existing [P95 canopy request](https://github.com/OSGeo/gdal/issues/13261) is related motivation, not a duplicate bug or authorization to contact the project.

## 2. Optional large-Byte optimization, independent of the correctness fix

For Byte input and geometric footprints of at least 65,536 cells, use **256 size_t counters** instead of a double vector and sort. Use the same valid-pixel loop and integer rank, then take the first bin whose cumulative count exceeds that rank. Other types and smaller windows keep the sorted path. On this 64-bit build the counters use 2 KiB; 6.26 million doubles take roughly 48 MiB before growth slack. Older and new Byte paths produced identical results on 1,260 seeded output cells across tiny/large footprints, all/partial NoData, different data types and transforms. The natively tested nth-element comparison also matched. This is a known technique, not a new generic quantile algorithm.

## Applications of the result

| Public Olympic Peninsula Meta/WRI v2 cutout, Byte | Exact rank + current sort | Exact rank + nth_element | Exact rank + guarded histogram |
| --- | ---: | ---: | ---: |
| 2501×2503 input → one q3 cell, already loaded | 204.4 ms | 84.2 ms | **33.0 ms** |
| Same crop → 3×3 q3 map, already loaded | 197.3 ms | 84.2 ms | **34.3 ms** |
| Read original COG window, retain its coordinates, produce 3×3 q3 | 186.0 ms | 74.6 ms | **46.0 ms** |

Output bytes are identical, including the 3×3 set of canopy heights. The dense forest cutout was selected via a coarse-preview mean to exercise varied heights, not as a random population sample. Each value is the median of three process medians, each of five warm calls, single warp worker. Native work includes mapping, valid-sample selection and destination writing to memory. The last row includes opening and reading the original local GeoTIFF crop but not downloading it. Peak process RSS on one-cell loaded input was about **146 MiB for sort or nth_element vs 82 MiB for hist**. The local COG-read 3×3 run was about 119 MiB for all three because of other allocations. Do not generalize these timings to small footprints, other dtypes or full-source downloads.

## What is verified

- Lean 4.19.0 checked exact rank bounds, identities and the witness, and that the histogram return satisfies the sorted cumulative-count condition. No custom axioms or sorryAx; not a proof of GDAL or a Float32 emulator.
- Both source diffs apply to current GDAL commit **34b78dc899e77b8a78a88eb8017cb9e3a357120e** (histogram is stacked after rank). The rank patch includes a proposed Python regression; its equivalent was executed through the GDALWarp C API, not as a Python GDAL pytest job. Neither diff was rebuilt as an entire current GDAL installation.
- For native comparison, the exact GDAL 3.12.2 warp translation unit was compiled with paired stock/rank/histogram/nth variants against the unchanged wheel GDAL and actual Rasterio public API. Instrumentation confirms the loader used the patched code. The test-only private-symbol bridge aborts if the unrelated Sum path runs; do not install these overlays for general use.
- Prefer the small correctness patch for independent review. Consider the histogram separately after full CI, guards and representative map workload review. No upstream submission or contact.

Run bash reproduce.sh for the core replay, or bash reproduce.sh --real to fetch original public tiles (roughly 380 MB total). Raw tiles are not redistributed. Source checksums, cutout details, timings, exact stages and batch controls are in the archive.

Sources: [GDAL resampling docs](https://gdal.org/en/stable/programs/gdal_options/warp_resampling.html), [current warp source](https://github.com/OSGeo/gdal/blob/34b78dc899e77b8a78a88eb8017cb9e3a357120e/alg/gdalwarpkernel.cpp#L8295-L8340), [Meta/WRI v2 open data](https://registry.opendata.aws/dataforgood-fb-forestsv2/), [v1 open data](https://registry.opendata.aws/dataforgood-fb-forests/).
