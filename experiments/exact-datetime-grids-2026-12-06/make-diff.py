"""Build a small local patch against the pinned upstream Python sources."""
from pathlib import Path
from difflib import unified_diff
pin = Path("pinned")
g = Path("exact.py").read_text()
add = g[g.index("_U64_MAX"):g.index("\ndef install_local_replay")].strip()
add = add.replace("-> np.ndarray:", "-> npt.NDArray[np.int64]:")
p = Path("pandas/core/arrays/datetimes.py")
old = (pin/p).read_text()
beg = old.index("            # Create a linearly spaced date_range in local time")
end = old.index("\n\n",beg)
new = (
    old[:beg] +
    '            periods = cast("int", periods)\n' +
    '            i8values = generate_even_range(start._value, end._value, periods)' +
    old[end:]
)
new = new.replace("    generate_daily_offset_range,\n", "    generate_daily_offset_range,\n    generate_even_range,\n")
def diff(before,after,p):
    return "".join(unified_diff(before.splitlines(keepends=True),after.splitlines(keepends=True),
                                "a/"+str(p) if before else "/dev/null","b/"+str(p)))
pdiff=diff(old,new,p)
p = Path("pandas/core/arrays/_ranges.py")
old = (pin/p).read_text()
assert old.count("def generate_regular_range(")==1
new = old.replace("def generate_regular_range(",add+"\n\n\ndef generate_regular_range(")
pdiff+=diff(old,new,p)
p = Path("pandas/tests/indexes/datetimes/test_integer_even_range.py")
pdiff+=diff("",Path(p.name).read_text(),p)
Path("date-range-only.diff").write_text(pdiff)
