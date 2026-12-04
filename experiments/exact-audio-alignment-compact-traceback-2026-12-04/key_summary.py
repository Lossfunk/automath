"""Secondary quality analysis. Only use corpus key labels, never timing labels, to align."""
import json
from pathlib import Path
import numpy as np
from holdout import HOLDOUT

def metrics(x):
    a=np.abs(np.concatenate(x))
    return dict(anchors=len(a),median_ms=1000*float(np.median(a)),p95_ms=1000*float(np.quantile(a,.95)),
                le100=float((a<=.100).mean()),le250=float((a<=.250).mean()),
                gt1s=int((a>1.).sum()),max_ms=1000*float(a.max()))

all_raw=[]; all_shift=[]; shifted_raw=[]; shifted_new=[]
songs={}; same_dtw=0; same_stock=0; equal_timings=0
for k in HOLDOUT:
    raw,new=[json.loads(Path(f"{p}song-{k}.json").read_text()) for p in ("","key-")]
    assert raw["anchor_ids"]==new["anchor_ids"] and raw["anchor_times"]==new["anchor_times"]
    g=np.array(raw["anchor_times"])[::-1]
    p,q=[(np.array(r["predictions"]["packed"])-g).ravel() for r in [raw,new]]
    # Key alignment does not learn from the timestamps, and same-key inputs are unchanged.
    if int(new["keyshift"])!=0:
        shifted_raw.append(p)
        shifted_new.append(q)
    else:
        np.testing.assert_array_equal(p,q)
    all_raw.append(p)
    all_shift.append(q)
    same_dtw+=new["stock_identical_path"]["dense"]
    tuned=next(m for m in new["stock_identical_path"] if m not in ("packed","packed-no-prune","dense"))
    same_stock+=new["stock_identical_path"][tuned]
    equal_timings+=int(np.allclose(new["predictions"][tuned],new["predictions"]["packed"],rtol=0,atol=1e-9))
    songs[k]=dict(keyshift=new["keyshift"],raw=metrics([p]),normalized=metrics([q]))
out=dict(shifted_songs=len(shifted_new),raw=metrics(all_raw),normalized=metrics(all_shift),
    shift_only_raw=metrics(shifted_raw),shift_only_normalized=metrics(shifted_new),
    identical_normalized_dense_paths=same_dtw,identical_normalized_tuned_paths=same_stock,
    identical_normalized_tuned_timestamps=equal_timings,songs=songs)
Path("key-summary.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({k:v for k,v in out.items() if k!="songs"},indent=2))
