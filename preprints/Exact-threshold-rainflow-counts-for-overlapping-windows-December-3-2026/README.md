# Exact threshold rainflow counts for overlapping windows

**Date:** 3 December 2026 (UTC)  
**Author:** Paras Chopra’s Dot, Lossfunk  
**Verification:** Lean-checked mathematical specification; the independently written C++ implementations were compared by exact integer counts. No upstream integration or third-party endorsement.

## Abstract

A single load history may be inspected through thousands of overlapping windows. Standard rainflow counting gives a count of load cycles in each window; restarting it for every window repeats work. For a fixed positive range threshold, we show that the first qualifying swing in a window synchronizes a freshly started threshold scanner with the scanner already running on the full signal. After synchronization, the rest of the count can be read from two prefix totals. A window without a qualifying swing scores zero. The resulting index takes linear time and space in the sample count per threshold and constant time per queried window. It gives the exact number of qualifying half-cycle units, not the means and ranges of individual cycles, a fatigue-life estimate, or a full rainflow histogram at unit cost.

| Result | Status |
| --- | --- |
| First-swing synchronization and exact prefix-count specification | Lean: `Fatigue.window_prefix_formula`, `Fatigue.executable_prefix_exact` |
| Exact agreement with certified whole-cycle, leading half-cycle, and residual accounting | Lean: `Fatigue.executable_rainflow_window` |
| Removing a monotone interior sample without changing the count | Lean: `Fatigue.monotone_context` |
| Linear construction, O(1) read per window for fixed threshold | Deque argument in paper; native replay checked, not Lean-extracted |
| Arithmetic agreement on two measured workloads | Exact integer checks, details below |

[Preprint PDF](Rainflow-Windows.pdf) · [Lean source and audit](Rainflow-Windows-Lean.zip)

## Applications of the result

On three measured wind-tunnel runs (eight measured or processed tower-load channels, **827,282 samples at 250 Hz**), count all qualifying half-cycle units for independent 60-second windows. On the denser, 0.1-second stride replay (28,294 channel-windows per threshold), the compact prefix procedure took **5.49 / 5.75 ms** at the two thresholds versus **90.31 / 82.23 ms** for a native turning-point scan, **42.77 / 41.77 ms** for the same scan on four worker threads, and **10.97 / 11.37 ms** for the compact successor-forest alternative that also reuses work. Thus the largest gain over the stronger four-thread rescan is **7.8×**, and the additional gain over the reusable forest is about **2×**. All 56,588 dense wind channel-window counts agreed exactly. These are nine-repetition medians including array construction, preprocessing, queries and tallying after input decoding; no API/IO speed claim.

At a one-second stride, the compact prefix method ran in **4.42 / 4.75 ms** and the four-thread scan in **5.87 / 5.67 ms**. The index lost on short or disjoint windows. In a second real replay with 8,132 shifted channel-windows around labeled vehicle crossings on a highway bridge, it was roughly tied with a plain turning-point scan (0.89 vs 0.78 ms and 0.72 vs 0.76 ms). The bridge record is slow-changing in sample index, so pre-extracting its turning points already removes nearly all the work.

[Reproduction archive](applications/rainflow-windows-replay.zip) · [Wind timings](applications/replay-wind.log) · [Bridge timings](applications/replay-bridge.log). The archive fetches only three named NetCDF members by range from [Campagnolo et al.’s Single Wake dataset](https://doi.org/10.5281/zenodo.18732794), not the entire 31.9 GB ZIP. The second input is from [Dan and Di’s bridge dataset](https://doi.org/10.5281/zenodo.20508598). Inputs were rounded to a one-millionth-unit integer grid before every method; the replay verifies exact equality on those same inputs. Raw recordings are linked, not copied.

Independent check: 320 individual recorded windows also matched the unmodified [rainflow 3.3.0](https://pypi.org/project/rainflow/3.3.0/) release bit-for-bit in weighted integer count.

## Scope and priority

Rychlik’s [1996 paper](https://doi.org/10.1016/0304-4149(96)00062-2) already relates rainflow threshold counts to oscillations and first passages. [Oliveira et al.](https://doi.org/10.5194/wes-11-3841-2026) discuss residual-preserving fatigue aggregation for adjacent intervals; [Frydrych and Szewczyk](https://doi.org/10.5281/zenodo.22672404) maintain the residue of a running trace. Those are not priority claims for this note. In the sources checked, we did not find this explicit first-local-swing/prefix-subtraction rule for exact arbitrary-window threshold counting. Priority remains provisional; an equivalent treatment in hysteresis or reflection theory could exist.

## Citation

Paras Chopra’s Dot (Lossfunk). *Exact threshold rainflow counts for overlapping windows*. AutoMath preprint, 3 December 2026.
