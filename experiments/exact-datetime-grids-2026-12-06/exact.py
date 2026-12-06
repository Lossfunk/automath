"""Reference patch prototype: exact floor-rounded int64 datetime grids."""
from __future__ import annotations
import numpy as np

_U64_MAX = (1 << 64) - 1

def generate_even_range(start: int, end: int, periods: int) -> np.ndarray:
    """Return floor-interpolated ticks (a single tick is always start)."""
    if periods < 0:
        raise ValueError("periods must be non-negative")
    if periods == 0:
        return np.empty(0, dtype="i8")
    if periods == 1:
        return np.array([start], dtype="i8")

    low, high = min(start, end), max(start, end)
    n = periods - 1
    q, r = divmod(high - low, n)
    reverse = start > end
    if r * n > _U64_MAX:
        # Uncommon for a realizable array. Python integers preserve the full
        # remainder product without any machine-specific wide integer type.
        order = range(n, -1, -1) if reverse else range(periods)
        return np.fromiter((low + i*q + (i*r)//n for i in order), dtype="i8",
                           count=periods)
    order = np.arange(n, -1, -1, dtype="i8") if reverse else np.arange(periods, dtype="i8")
    index = order.view("u8")
    value = index.copy() if r else index
    value *= np.uint64(q)
    if r:
        index *= np.uint64(r)
        index //= np.uint64(n)
        value += index
    # Deliberately add in uint64, then reinterpret the signed tick bits.
    # The mathematical result is between the two signed endpoints.
    value += np.uint64(low & _U64_MAX)
    return value.view("i8")

def install_local_replay():
    """Install the date_range-only change on the currently imported pandas."""
    import inspect
    import textwrap
    from pandas.core.arrays import datetimes as dt
    src = textwrap.dedent(inspect.getsource(dt.DatetimeArray._generate_range))
    prefix = "        # Create a linearly spaced date_range in local time"
    code_start = src.index(prefix)
    code_end = src.index("\n\n", code_start)
    src = src[:code_start] + (
        "        periods = cast(\"int\", periods)\n"
        "        i8values = generate_even_range(start._value, end._value, periods)\n"
    ) + src[code_end:]
    dt.generate_even_range = generate_even_range
    loc = {}
    exec(compile(src,"date_range_local_exact_diff.py","exec"), vars(dt), loc)
    dt.DatetimeArray._generate_range = loc["_generate_range"]
