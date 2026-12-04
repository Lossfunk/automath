"""Summarize the frozen holdout; count each direction independently."""
from collections import defaultdict
import csv
import json
from pathlib import Path
import statistics
import sys
import numpy as np
from holdout import HOLDOUT

cfg=json.loads(Path("tuning.json").read_text())
target=cfg["locked"]
parts=[(s,json.loads(Path(f"song-{s}.json").read_text())) for s in HOLDOUT if Path(f"song-{s}.json").exists()]
modes=tuple(dict.fromkeys(("dense","default",target,"packed","packed-no-prune")))
bins=(.050,.100,.250,.500)
stats={m:defaultdict(list) for m in modes}
e={m:[] for m in modes}
details=[]
pairdiff=[]
attr=[]
for k,r in parts:
    details.append(dict(song=k,n=r["timings"][0]["n"],m=r["timings"][0]["m"],
        measure_reference=r["anchor_counts"],feature_seconds=r["feature_seconds"]))
    refs=np.asarray(r["anchor_times"])[::-1,:]
    for mode in modes:
        rows=[d for d in r["timings"] if d["mode"]==mode]
        med=statistics.median(d["seconds"] for d in rows)
        mem=statistics.median(d["rss_kib"] for d in rows)
        maxmem=max(d["rss_kib"] for d in rows)
        p=np.asarray(r["predictions"][mode])
        err=np.abs(p-refs)
        details[-1][mode]=dict(seconds=med,rss_kib=mem,maxrss_kib=maxmem,native_path=r["stock_identical_path"][mode],
            mae=float(err.mean()),p50=float(np.median(err)),p95=float(np.quantile(err,.95)),le100=float((err<=.100).mean()))
        e[mode].extend(err.ravel().tolist())
        stats[mode]["seconds"].append(med)
        stats[mode]["rss_mib"].append(mem/1024)
        stats[mode]["maxrss_mib"].append(maxmem/1024)
        stats[mode]["identical"].append(r["stock_identical_path"][mode])
    d=(np.asarray(r["predictions"]["packed"])-np.asarray(r["predictions"][target]))
    pairdiff.extend(d.ravel().tolist())
    for i,j in np.ndindex(d.shape):
        attr.append((abs(d[i,j]),k,i,r["anchor_ids"][j],float(refs[i,j]),float(r["predictions"][target][i][j]),float(r["predictions"]["packed"][i][j])))
    details[-1]["diff_max_seconds"]=float(np.abs(d).max())
    details[-1]["diff_moved_100ms"]=int(np.sum(np.abs(d)>.100))
if not parts: raise ValueError("No data")
measure_counts=np.array([x["measure_reference"] for x in details]).sum(axis=0)
out=dict(n_songs=len(parts),matched_counts=measure_counts.tolist(),total_feature_seconds=sum(x["feature_seconds"] for x in details),stock_block=target,cap_kib=cfg["cap_kib"],modes={})
ref=np.array(stats[target]["seconds"])
for mode in modes:
    st=stats[mode]
    ts=np.array(st["seconds"])
    errs=np.asarray(e[mode])
    out["modes"][mode]=dict(total_seconds=float(ts.sum()),median_seconds=float(np.median(ts)),
        median_rss_mib=float(np.median(st["rss_mib"])),max_rss_mib=max(st["maxrss_mib"]),
        count_faster_than_tuned=int((ts<ref).sum()),identical_path_count=sum(st["identical"]),
        count_inside_cap=int(np.sum(np.asarray(st["maxrss_mib"])<=cfg["cap_kib"]/1024)),
        median_error_ms=1000*float(np.median(errs)),p95_error_ms=1000*float(np.quantile(errs,.95)),
        mean_error_ms=1000*float(errs.mean()),coverage={str(round(b*1000)):float((errs<=b).mean()) for b in bins})
stock_oracle=0.
oracle_names=defaultdict(int)
for x in details:
    _,name=min((x[m]["seconds"],m) for m in ("dense",target) if x[m]["maxrss_kib"]<=cfg["cap_kib"])
    stock_oracle+=x[name]["seconds"]; oracle_names[name]+=1
out["retrospective_stock_oracle"]={"seconds":stock_oracle,"selections":dict(oracle_names)}
z=np.abs(np.array(pairdiff))
out["timestamp_disagreement"]=dict(count=int((z>1e-9).sum()),total=len(z),over_50ms=int((z>.050000001).sum()),over_100ms=int((z>.100000001).sum()),
        over_250ms=int((z>.250000001).sum()),max_ms=float(1000*z.max()))
top=sorted(attr,key=lambda x:x[0],reverse=True)[:10]
out["largest_timestamp_disagreements"]=[dict(seconds=d,song=k,source=["HU33","SC06"][i],measure=m,
    tuned_error_ms=1e3*abs(b-t),packed_error_ms=1e3*abs(a-t)) for d,k,i,m,t,b,a in top if d>1e-9]
a,b=np.array(e["packed"]),np.array(e[target])
out["crossed_100ms"]=dict(packed_only=int(np.sum((a>.1)&(b<=.1))),stock_only=int(np.sum((b>.1)&(a<=.1))))
out["worst_pairwise_song_p95_delta_ms"]=1000*max(abs(x["packed"]["p95"]-x[target]["p95"]) for x in details)
if len(sys.argv)>1:
    assert len(parts)==22
    Path("summary.json").write_text(json.dumps(dict(summary=out,songs=details),indent=2)+"\n")
print(json.dumps(out,indent=2))
