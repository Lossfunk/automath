# Exact fixed-count pandas datetime grids

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Applications of the result

Pandas `date_range(start, end, periods=..., freq=None)` stores timestamps as integers, but spaces them using float64. Three distinct errors reproduced in **pandas 3.1.2 / NumPy 2.5.5** on x86-64. They also reproduced using the pinned development Python generator with the same installed binary dependencies.

| Native witness | Unpatched | Local exact grid |
| --- | --- | --- |
| 3 ticks from 2020-01-01 +1 ns to 2021-01-01 +3 ns | Ends 2 ns early; `inclusive="left"` returns 3 ticks because the end does not match | Returns the exact endpoints with `both`, 2 ticks with `left` |
| 23 distinct ticks from 0 to 30 ns | Middle tick becomes 14 ns instead of 15 | Middle tick is 15 ns |
| 3 ticks spanning 1700 to 2100 at ns resolution | Ascending last tick lands in 1992, with a cast warning; descending raises a NumPy casting error | Exact endpoints in both orders, with no cast warning |

This also affects datetime `interval_range` and `cut`. For the year above, in a constructed right-closed two-bin example, events at the requested final timestamp and one nanosecond before it were both dropped. The patched grid assigned them to the final bin. This is a reproducible application witness, not a prevalence estimate. Use fixed-count ranges with nanosecond resolution to reproduce the year and century cases.

## Local patch and verification

For nonnegative span `d`, `n=periods-1`, and `d=q*n+r`, floor interpolation is exactly `i*q + (i*r)//n`. The offset is bounded by `d` even if a signed 64-bit temporary could not store `d`. Descending is the reverse of the anchored ascending floor grid. The prototype tests the remainder-product bound before using unsigned NumPy arrays; the byte reinterpretation implements signed timestamps. The very large-array fallback uses Python integers. DateTime rounding remains floor; the separate `timedelta_range` path and fixed-frequency date ranges are unchanged. This deliberately does not pick a new timedelta rounding convention.

Seven Lean lemmas check exact decomposition, offset bounds, exact endpoints, reversal, origin shift, product guard, and interval containment. Lean proves the math, not the Python binary. **1,363,954 ticks** from seeded grids match a separate big-integer barycentric oracle. **13 new regression cases fail before**; **661 tests pass after**, including the datetime range and interval range suites from 3.1.2. The patch applies to pinned development Python source and the before/after witnesses were exercised against that code; no full development build or CI claim. A tiny constructor microbenchmark is included to check cost, not as a global pandas speedup.

## Reproduce

Install Python 3.12 with pandas 3.1.2 and NumPy 2.5.5. Run `python native.py` for the unpatched witnesses, then `python verify.py` for the local exact grid, trim/interval controls, and matching oracle. With pytest and hypothesis installed, `PYTEST_DISABLE_PLUGIN_AUTOLOAD=1 python run_targeted.py` runs the wheel's existing targeted tests and the new regression tests. Run `Grid.lean` on Lean 4.19.0 with Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`; the [axiom audit](lean.txt) contains no `sorryAx`.

For the pinned-source replay, place the files `pandas/core/arrays/{datetimes.py,_ranges.py}` from [pandas 2bc7fa0](https://github.com/pandas-dev/pandas/tree/2bc7fa0b6e96cdce46896f36b4a48e55aa403cbd) under `pinned/`, run `python pinned_replay.py pinned`, apply `date-range-only.diff` under a copy of that tree, then run `pinned_replay.py` on the copy.

## Upstream context

[Historical #24110](https://github.com/pandas-dev/pandas/issues/24110) reported a wrong length caused by rounding *absolute* timestamps and its two-day example now passes. These failures arise in the remaining *origin-relative* calculation. [#72490](https://github.com/pandas-dev/pandas/issues/72490) and [#72501](https://github.com/pandas-dev/pandas/pull/72501) address a separate timedelta issue; the PR explicitly puts oversized spans out of scope. The dated-grid patch leaves the other author's PR untouched. The integer method is standard; the contribution is the precise remaining cases, their downstream witness, and a date-only local patch. Follow the [pandas automated contributions policy](https://pandas.pydata.org/docs/dev/development/contributing.html#automated-contributions-policy). Nothing has been sent upstream.
