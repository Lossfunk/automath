"""Package derived benchmark evidence, no audio or source annotation timestamps."""
from pathlib import Path
import json
from zipfile import ZipFile,ZIP_DEFLATED
import numpy as np
from holdout import DEV,HOLDOUT

with ZipFile("holdout-replay.zip","w",compression=ZIP_DEFLATED,compresslevel=9) as z:
    for name in ("tuning.json","summary.json","key-summary.json","one-shot.jsonl","one-shot-keys.jsonl","holdout-inputs.sha256"):
        z.write(name)
    for prefix,k in [("",k) for k in DEV+HOLDOUT]+[("key-",k) for k in HOLDOUT]:
        data=json.loads(Path(f"{prefix}song-{k}.json").read_text())
        truth=np.array(data.pop("anchor_times"))[::-1,:]
        preds={m:np.array(a) for m,a in data.pop("predictions").items()}
        stock=json.loads(Path("tuning.json").read_text())["locked"]
        data["signed_errors_ms"]={m:np.round((p-truth)*1000,6).tolist() for m,p in preds.items()}
        data["packed_minus_tuned_ms"]=np.round((preds["packed"]-preds[stock])*1000,6).tolist()
        z.writestr(f"derived-{prefix}song-{k}.json",json.dumps(data,separators=(",",":"))+"\n")
