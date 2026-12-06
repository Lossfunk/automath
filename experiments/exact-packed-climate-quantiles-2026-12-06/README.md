# Exact climate-grid quantiles from stored integer ranks

## Applications of the result

Xarray/Dask users [have reported slow exact quantiles](https://github.com/pydata/xarray/issues/9692); the current library is the comparator here, not the issue's historical timing. On the [public Xarray tutorial NCEP temperature grid](https://docs.xarray.dev/en/v2026.12.0/generated/xarray.tutorial.load_dataset.html), each temperature is stored as a signed 16-bit integer with a positive scale. That keeps the temperature order unchanged: find the two required ranks in integer counts and decode only those values. Interpolate with the same floating-point expression as NumPy.

On 3,869,000 temperatures (2,920 times × 1,325 grid cells), all **7,950** quantile answers matched exactly. Timings below are medians of nine calls including opening the local NetCDF file, reading data, compute and interpolation; page cache is warm, not a cold disk or cluster benchmark. Each process imported the same Python stack. Xarray 2026.12.0, Dask 2026.11.0, NumPy 2.5.5, SciPy 1.18.1; native single-thread C++17 built with GCC.

| Method | Median | Peak process RSS |
| --- | ---: | ---: |
| Xarray/Dask with time chunks, 1 worker | 160.0 ms | 178 MiB |
| Tuned Xarray/Dask, full time per tile, 4 workers | 50.2 ms | 200 MiB |
| Eager NumPy, in-place unpacked partition | 74.1 ms | 148 MiB |
| Packed NumPy partition, decode endpoints only | 48.2 ms | 118 MiB |
| Full native histogram | 19.5 ms | 118 MiB |
| Paged one-pass native histogram | 19.2 ms | 118 MiB |
| Two-stage radix refinement | 33.4 ms | 118 MiB |

Use direct counting on this file. The initially proposed two-pass refinement lost to direct counting here, though it won on the long full-16-bit uniform synthetic control (14.8 vs 51.9 ms). A small packed NumPy partition won on the 16-step control (0.52 vs 3.39+ ms for counting variants). The packed NumPy reference achieves essentially the same memory saving without C++; count-based speed is the additional benefit. Entire file materialization remains in these prototypes. Distributed shuffle avoidance is a mathematical possibility from mergeable counts, not something measured here.

Do **not** force this path on a gridded float product. On the independent [2024 NOAA global NCEP file](https://downloads.psl.noaa.gov/Datasets/ncep.reanalysis/surface/air.sig995.2024.nc), naive encoding as tenths would change 4,671,972 of 15,389,568 original floats and collapse 2,456 distinct values to 1,315. No rounded quantiles are offered as exact. Scope is explicitly packed 16-bit input, positive affine decoding that is monotone on that support, and linear quantiles; no automatic engine patch.

### Mathematical guarantee and references

Lean 4.19.0 checks the rank-offset identity, disjoint crossing ranges, additive/mergeable counts, 16-bit bucket reconstruction, and order preservation under positive integer affine scaling (equivalently rational with common positive denominator). This does not verify the C++/Python or IEEE floating-point path. Native checks cover the real grid plus 3,360 synthetic reference outputs per implementation with ties, missing values, all-missing columns, and boundary, repeated and out-of-order probabilities.

Histogram selection and radix refinement are established (see [Parallel selection on GPUs](https://icl.utk.edu/files/publications/2019/icl-utk-1310-2019.pdf)); the contribution here is an application and comparator-aware measurement, not novelty or upstream adoption.

### Reproduce

From the archive: install the versions above with Python 3.12, run `bash fetch.sh`, compile with `g++ -O3 -Wall -Wextra -std=c++17 -shared -fPIC select.cc -o libselect.so`, then run `python replay.py`, `python replay.py controls`, and `lean BucketRank.lean`. Select a comparator with `python replay.py tuned4` or `python replay.py hist`. Optional global-format check requires h5netcdf and h5py and `bash fetch.sh global; python check_global.py`. Neither dataset is redistributed.
