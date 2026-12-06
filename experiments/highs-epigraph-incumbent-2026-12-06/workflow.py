"""30-second process budget for relaxed search followed by full-row polishing."""
from pathlib import Path
import sys,subprocess,time
seed=sys.argv[1]
mode=sys.argv[2] if len(sys.argv)>2 else "relax"
assert mode in ("stock","relax")
prefix=f"workflow-{seed}" if mode=="relax" else f"workflow-stock-{seed}"
x=Path(f"{prefix}-repair.npy"); y=Path(f"{prefix}-polished.npy")
for p in (x,y):p.unlink(missing_ok=True)
t=time.monotonic()
try:
    search = ["relax.py","24",seed,str(x)] if mode=="relax" else ["stock_hook.py",seed,str(x)]
    subprocess.run([sys.executable,"-u",*search],timeout=26,check=True)
except subprocess.TimeoutExpired:
    print("Search was stopped externally at 26s",flush=True)
room=30-(time.monotonic()-t)
assert room>0 and x.exists()
subprocess.run([sys.executable,"-u","polish.py",str(x),str(y),str(max(.1,room-.8))],timeout=room,check=True)
print("WORKFLOW WALL",time.monotonic()-t,flush=True)
