from pathlib import Path
import json,math
import csv

vs=['wheel','stock','guarded']
rec=[{(r['case'],r['method']):r for r in (json.loads(l) for l in Path('spline-'+v+'.jsonl').read_text().splitlines())} for v in vs]
assert all(len(x)==8 for x in rec)
summary=[]
for key in rec[0]:
    trio=[d[key] for d in rec]
    for k in ('coef_sha256','prediction_sha256','warnings'):
        assert all(t[k]==trio[0][k] for t in trio), (key,k)
    nums=[float.fromhex(s) for t in trio for s in t['condition_hex']]
    ulps=max((abs(x-nums[0])/math.ulp(nums[0]) for x in nums))
    assert ulps<=8, (key,ulps)
    row={'case':key[0],'method':key[1],'n':trio[0]['n'],'coefficients':trio[0]['coefficients'],
         'whole_ms':{v:r['whole_ms'] for v,r in zip(vs,trio)},
         'condition_ms':{v:r['condition_ms'] for v,r in zip(vs,trio)},'max_ulp':ulps,
         'warnings':trio[0]['warnings']}
    summary.append(row)
    print(json.dumps(row))
Path('spline-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
