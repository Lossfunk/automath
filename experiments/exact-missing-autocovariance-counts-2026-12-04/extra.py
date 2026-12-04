"""Build missing pinned Mathlib modules into the selected local build cache."""
import os
from pathlib import Path
import re
import subprocess
import sys

m=Path(sys.argv[1]).resolve()
overlay=m/".lake/build/lib/lean"
paths=[Path(p) for p in os.environ["LEAN_PATH"].split(":")]
def ensure(mod):
    suffix=Path(*mod.split("."))
    if any((p/suffix.with_suffix(".olean")).exists() for p in paths):
        return
    src=suffix.with_suffix(".lean")
    if not (m/src).is_file():
        return
    for name in re.findall(r"^import +([A-Za-z0-9_.]+)",(m/src).read_text(),re.M):
        ensure(name)
    out=(overlay/suffix).with_suffix(".olean")
    out.parent.mkdir(parents=True,exist_ok=True)
    print("Building",mod,flush=True)
    subprocess.run(["lean","-o",out,src],cwd=m,check=True)
ensure("Mathlib.Data.Int.Interval")
ensure("Mathlib.Algebra.BigOperators.Group.Finset.Sigma")
