from collections import Counter
from pathlib import Path
from statistics import median
import csv
import json

def extract(f):
    path=Path(f)
    return json.loads(path.read_text()) if path.exists() and path.stat().st_size else None
out=[]
conflicts=[]
for style,name in [("spending","spending.json"),("one-sided","one-sided.json"),
                   ("strata","strata-llama.json"),("strata","strata-gemma.json")]:
    raw=extract(name)
    if raw is None:continue
    for f,info in raw.items():
        is_strata=style=="strata"
        rows=info["details" if is_strata else "rows"]
        for k,T in info["thresholds"].items():
            methods=list(rows[0]) if is_strata else list(rows[0][k])
            for m in methods:
                records=[r[m][k] if is_strata else r[k][m] for r in rows]
                dec=Counter(x["decision"] for x in records)
                gold=info["gold"]
                ok="pass" if gold>=T else "fail"
                wrong=dec["fail" if ok=="pass" else "pass"]
                out.append(dict(style=style,family=f,threshold=k,total_gate=T,method=m,
                   runs=len(records),correct=dec[ok],wrong=wrong,abstain=dec["abstain"],
                   reads=median(r["reads"] for r in records),
                   scored=median(r["gold_tasks"] if is_strata else r["scored"] for r in records)))
if out:
    with open("summary.csv","w",newline="") as fd:
        w=csv.DictWriter(fd,list(out[0]));w.writeheader();w.writerows(out)
    for d in out:
        if d["threshold"] in ("15","20","30","50","local_+0") and d["method"] in (
                "full-at-look","arrival","pooled","proportional","neyman","pooled-spending"):
            print(d["style"],d["family"],d["threshold"],d["method"],d["reads"],
                  (d["correct"],d["wrong"],d["abstain"]))
