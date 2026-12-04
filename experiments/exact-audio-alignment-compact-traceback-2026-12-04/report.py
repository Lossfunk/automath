"""Turn completed replay data into the private application-note supplement."""
import json
from pathlib import Path
import numpy as np
raw=json.loads(Path("summary.json").read_text())
s=raw["summary"]; names=s["modes"]; p=names["packed"]; w=names[s["stock_block"]]
k=json.loads(Path("key-summary.json").read_text())
ones=[r for ln in Path("one-shot.jsonl").read_text().splitlines() for r in json.loads(ln)]
assert len(ones)==44
norm=[r for ln in Path("one-shot-keys.jsonl").read_text().splitlines() for r in json.loads(ln)]
assert len(norm)==44
for prefix,runs in (("",ones),("key-",norm)):
    for run in runs:
        records=json.loads(Path(f"{prefix}song-{run['song']}.json").read_text())["timings"]
        assert run["cost"]==records[0]["score"]
def oneshot(m,seq):
    runs=[x for x in seq if x["mode"]==m]
    assert len(runs)==22
    return sum(x["seconds"] for x in runs),np.median([x["rss_kib"]/1024 for x in runs])
u,ur=oneshot(s["stock_block"],ones); v,vr=oneshot("packed",ones)
ku,kur=oneshot(s["stock_block"],norm); kv,kvr=oneshot("packed",norm)
δ=100*(1-kv/ku)
Δ=100*(1-v/u)
p5=k["songs"]["05"]
nmarks=s["matched_counts"][-1]
stock_speed=s["retrospective_stock_oracle"]["seconds"]
rows="\n".join(f"| {label} | {m['total_seconds']:.3f} s | {m['median_rss_mib']:.1f} MiB | {m['max_rss_mib']:.1f} MiB | {m['count_inside_cap']}/22 |"
               for label,m in (("Stock dense",names["dense"]),("Tuned stock low-memory",w),("Packed, no pruning",names["packed-no-prune"]),("Packed with pruning",p)))
timing_quality="\n".join(f"| {label} | {m['median_ms']:.1f} ms | {m['p95_ms']:.1f} ms | {100*m['le100']:.1f}% | {100*m['le250']:.1f}% |"
                         for label,m in (("Uncorrected chroma",k["raw"]),("Known-key normalization",k["normalized"])))
disp=s["timestamp_disagreement"]
if disp["count"]:
    timing_comparison=f"The low-memory stock and packed routines differed at {disp['count']:,} timestamps; {disp['over_100ms']:,} moved by more than 100 ms and the maximum move was {disp['max_ms']:.1f} ms."
else:
    timing_comparison=f"Packed and tuned low-memory stock produced identical transferred timestamps in all {disp['total']:,} comparisons."
summary=f"On 22 held-out Schubert songs, **{w['total_seconds']:.2f} → {p['total_seconds']:.2f} s** for exact paths on cached features against tuned low-memory stock; **{ku:.2f} → {kv:.2f} s** including WAV-to-timestamps with known-key normalization. Packed matched the dense path on **{names['dense']['identical_path_count']}/22**. Checking the human marks exposed a key mismatch in the shared feature pipeline; using published recording keys reduced 95th-percentile timing error from **{k['raw']['p95_ms']/1000:.2f} s to {k['normalized']['p95_ms']/1000:.3f} s**."
Path("inline.txt").write_text(summary)
Path("HOLDOUT.md").write_text(f"""# Exact alignment: a 22-song holdout

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

{summary}

[Original proof and prototype](README.md) · [Replay evidence](holdout-replay.zip) · [Holdout script](holdout.py) · [Input hashes](holdout-inputs.sha256)

## What was frozen before comparison

The test was whether the two-bit trace still saves time when the library’s low-memory mode is tuned under the same **96 MiB process peak RSS budget**, and whether transferring measure boundaries still agrees with the known timings. We used HU33 and SC06 from [Schubert Winterreise v1.0](https://doi.org/10.5281/zenodo.3968389), songs 01 and 14 for development and all 22 other songs for evaluation. Weiß et al. describe how both recordings’ measure positions were manually marked in [§4.1 of the dataset paper](https://doi.org/10.1145/3429743). The holdout is by song, not performer.

The DTAIDistance v2.5.1 sweep tried its default low-memory block size (1,000) and explicit limits of 128, 512, 1,024, 1,536 and 2,048. Lowest sum of development medians among runs within the cap selected **{s['stock_block']}**. The cap applies to the isolated cached-feature path benchmark. All compared implementations use identical 12-channel quantized chroma, step rules and squared Euclidean objective; paths are checked for valid endpoints, steps and exact integer cost. For one source frame, the time map is the midpoint of the earliest and latest mapped target frames; fractional frame positions interpolate linearly. We match numeric measures by occurrence with equal multiplicities, exclude non-measure markers and out-of-range times, and score both directions. Of {s['matched_counts'][0]:,} HU33 and {s['matched_counts'][1]:,} SC06 eligible numeric annotations, {nmarks:,} measure pairs survived matching and endpoint checks. Hand-marked times were not used to construct either path.

## Cached features versus one-shot utility

| Method | Sum of per-song median path times | Median of song peak RSS medians | Largest peak RSS | Songs where every run fit the cap |
| --- | ---: | ---: | ---: | ---: |
{rows}

Each method ran three times per song, rotated in fresh processes on one pinned AMD EPYC 9V74 logical CPU. Timing includes seed construction, feature casting for stock, and traceback, but excludes reading the cached feature files and all validation. Packed beat the tuned baseline on **{p['count_faster_than_tuned']}/22** tracks. Even a retrospective oracle selecting whichever measured stock option (dense or tuned) was faster per song while fitting 96 MiB took **{stock_speed:.3f} s**. This oracle is a comparison floor for those measured choices, not a deployed policy.

In a separate **warm-file, one-shot** replay covering WAV loading, chroma extraction, alignment and applying the time map, the cumulative time went from **{u:.3f} to {v:.3f} s** ({Δ:.1f}% less; one fresh-process run per method per song with alternating order). Median process peak RSS went from {ur:.1f} to {vr:.1f} MiB. After the key correction below, the one-shot run including lookup and chroma rotation went from **{ku:.3f} to {kv:.3f} s** ({δ:.1f}% less), with {kur:.1f} → {kvr:.1f} MiB median process peak RSS. The cached-feature speedup is not the one-shot speedup.

## Reliability: an exact objective can still produce the wrong musical answer

All four paths had exactly the same objective value on every held-out song. {timing_comparison} This is an empirical path/tie check, not a theorem about library tie-breaking. [A zero-cost example](check_transfer.py) gives scores of zero for two different paths yet places the same marker at 50 ms versus 25 ms.

More importantly, exact agreement **did not** make the time map musically good. D911-05’s median absolute error was {p5['raw']['median_ms']/1000:.2f} s for the shared uncorrected pipeline. Corpus metadata records different keys for {k['shifted_songs']} held-out songs. In a secondary experiment, motivated after observing the uncorrected errors, we rotated SC06’s chroma by the published key difference. This did not use the human timings, and the key offset was not estimated from the audio. The correction is standard feature alignment, not a new mathematical or novelty claim. The same dynamic program and packed implementation were used, and the no-pruning, dense, tuned and packed objectives still matched. After normalization, packed and tuned-stock timestamps matched on **{k['identical_normalized_tuned_timestamps']}/22** songs.

| Chroma representation | Median absolute timing error | 95th percentile | Within 100 ms | Within 250 ms |
| --- | ---: | ---: | ---: | ---: |
{timing_quality}

For D911-05 alone, the median fell to {p5['normalized']['median_ms']:.1f} ms. Even after correction, {k['normalized']['gt1s']} timestamps missed by more than one second; the largest error was {k['normalized']['max_ms']/1000:.2f} s. These results do not establish that any alignment is always accurate, or replace a test on unseen performers or recordings without known keys. The secondary runs check quality and exactness, and the one-shot replay includes lookup and normalization, not automatic key estimation.

## Reproduce

From the proof directory with Python 3.12 and NumPy 2.3.5, SciPy 1.17.0, DTAIDistance 2.5.1, GCC 14.2.0 (substitute allowed logical CPU IDs):

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python fetch_holdout.py
sha256sum -c holdout-inputs.sha256
gcc -O3 -march=native -Wall -Wextra -shared -fPIC band.c -o band.so
taskset -c 2 python holdout.py prepare $(seq -w 1 24)
taskset -c 2 python holdout.py tune
taskset -c 2 python holdout.py audit 01 14
taskset -c 2 python holdout.py audit
taskset -c 2 python one_shot.py >one-shot.jsonl
taskset -c 2 python one_shot.py --normalize >one-shot-keys.jsonl
python holdout.py keyaudit
python check_transfer.py
python summarize.py --write
python key_summary.py
python archive.py
```

The archive includes development timing rows, per-song derived error arrays and timing/RSS rows, and the one-shot observations. No source recordings or annotation files are redistributed. The [Lean source](Escape.lean) and [axiom audit](verification.txt) cover the exact-pruning/encoding mathematics, not the C implementation, chroma selection or real timing accuracy.
""")
