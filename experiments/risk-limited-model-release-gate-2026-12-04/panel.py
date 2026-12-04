"""Extract ordered PromptEval tasks and exact within-task acquisition costs."""
import json
import hashlib
from pathlib import Path
import sys
import numpy as np
import pyarrow.parquet as pq

FAMILIES={
 "llama":("meta_llama_llama_3_8b_instruct","meta_llama_llama_3_8b"),
 "gemma":("google_gemma_7b_it","google_gemma_7b")}
def load(p):
    a=pq.read_table(p)
    cols=[f"example_{i}" for i in range(len(a.column_names))]
    assert set(cols)==set(a.column_names)
    y=np.stack([a[c].to_numpy() for c in cols])
    assert y.shape[1]==100 and ((y==0)|(y==1)).all()
    return y.astype(np.uint8)

def collect(folder):
    mats={}
    manifest=[]
    for k,(new,base) in FAMILIES.items():
        data=[]
        for group,s in enumerate(sorted(p for p in folder.iterdir() if p.is_dir())):
            files=[s/f"{m}-00000-of-00001.parquet" for m in (new,base)]
            for f in files:
                manifest.append(dict(file=str(f.relative_to(folder)),sha256=hashlib.sha256(f.read_bytes()).hexdigest()))
            a,b=map(load,files)
            assert a.shape==b.shape
            data.append((a,b,np.full(len(a),group,np.int16)))
        assert len(data)==57
        a,b,g=map(np.concatenate,zip(*data))
        assert a.shape==(14042,100)
        n=b.sum(axis=1,dtype=np.int16)
        need=n+6
        y=(a.sum(axis=1)>=need)
        pref=a.cumsum(1)
        seen=np.arange(1,101)[None,:]
        ok=pref>=need[:,None]
        fail=seen-pref>100-need[:,None]
        assert np.all((ok|fail)[:,-1])
        calls=(ok|fail).argmax(1)+1
        calls[n>94]=0
        assert np.array_equal(y,ok[np.arange(len(n)),np.maximum(0,calls-1)])
        mats.update({f"{k}_{x}":z for x,z in zip(("base","gold","calls","subject"),(n,y,calls,g))})
    np.savez("panel.npz",**mats)
    Path("data-manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")

if __name__=="__main__": collect(Path(sys.argv[1]))
