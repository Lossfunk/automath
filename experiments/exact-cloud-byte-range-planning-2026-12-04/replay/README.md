# Reproduce

Run Python 3.12+ with no extra packages. Retrieve the exact public COG assets listed in the included source STAC item. They are not bundled. This downloads about 369 MB total.

```sh
python - <<'PY' > urls.txt
import json
d=json.load(open('sentinel-item.json'))
for k in ('red','nir'):
    print(k,d['assets'][k]['href'])
PY
while read -r band url; do curl -fL "$url" -o "$band.tif" || exit 1; done < urls.txt
sha256sum -c SHA256SUMS
taskset -c 0 python replay.py > new-results.json
```

Use an allowed core in place of 0, or omit `taskset -c 0` if unavailable. Compare byte totals, request totals, and the output checksums; CPU timings depend on hardware. The inputs are fetched only once; the planned reads are replayed locally over the original compressed bytes. Public imagery source: Sentinel-2 L2A via the [Earth Search Sentinel COG archive](https://registry.opendata.aws/sentinel-2-l2a-cogs/). Crop coordinates are generated from a fixed seed, not logs of real user queries.

The independent reference enumerates final groups for each exact count per object and combines count allocations across objects. The other baseline enumerates all per-object gap thresholds and selects the best feasible allocation under the whole query budget. `PLAN.md` gives the target and pre-test budget refinement. The 3,785 control cases are budget targets on 500 independently generated small instances; they are not part of the real-file byte total.
