"""Download PromptEval parquet shards from the pinned public archive and check SHA-256."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import subprocess

ROOT=Path("matrix")
REV="1639d5ea14c362f6964f260ae81bd903af760187"
URL=f"https://huggingface.co/datasets/PromptEval/PromptEval_MMLU_correctness/resolve/{REV}/"
items=json.loads(Path("data-manifest.json").read_text())
def fetch(item):
    path=ROOT/item["file"]
    path.parent.mkdir(exist_ok=True,parents=True)
    def valid():return path.exists() and hashlib.sha256(path.read_bytes()).hexdigest()==item["sha256"]
    if not valid():
        for suffix in ("?download=true",""):
            rc=subprocess.run(["curl","-fsSL","--max-time","90","--retry","2",URL+item["file"]+suffix,
                "-o",str(path)]).returncode
            if rc==0 and valid():break
    if not valid():raise RuntimeError(f"Missing or changed archive shard: {path}")
with ThreadPoolExecutor(max_workers=12) as pool:
    list(pool.map(fetch,items))
