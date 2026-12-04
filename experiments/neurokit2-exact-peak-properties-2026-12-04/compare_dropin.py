"""A thread-safe NumPy prototype against the equivalent in-place benchmark shim."""
from contextlib import nullcontext
from pathlib import Path
import argparse
import importlib.util
import json
import resource
import time
import warnings
import numpy as np
from replay import capture, check, read_ltdb, operator, nk
from replacement import signal_findpeaks_exact

p=argparse.ArgumentParser()
p.add_argument("--hybrid",action="store_true")
p.add_argument("--memory",choices=["stock","dropin"])
a=p.parse_args()
if a.hybrid:
    # Use the previously archived, independently reproduced SciPy experiment.
    f=Path("prior-peak/backend.py")
    spec=importlib.util.spec_from_file_location("peak_backend",f)
    prior=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(prior)
x=(np.load("ecg.dat")["ecg"].astype(np.float64)-1024)/200.
todo=[("SciPy ECG 1000",x[:1000],{"relative_height_min":0}),("SciPy ECG full",x,{}),
      ("PhysioNet LTDB 14046",read_ltdb(),{})]
if a.memory:
    run=nk.signal_findpeaks if a.memory=="stock" else signal_findpeaks_exact
    base=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    out=run(x)
    print(json.dumps(dict(mode=a.memory,peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                          pre_work_rss_kib=base,n=len(x),peaks=len(out["Peaks"]))))
    raise SystemExit
res=[]
for name,x,kw in todo:
    stock=capture(x,kw,"stock")
    modes=["numpy","dropin","native"]+(["prior-scipy"] if a.hybrid else [])
    t={k:[] for k in modes}
    def context(k):
        return prior.backend("hybrid") if k=="prior-scipy" else nullcontext()
    def setup(k):
        return operator({"numpy":"search_reuse_dist","native":"merge_reuse_dist"}.get(k,"stock"))
    def fn(k):
        return signal_findpeaks_exact if k in ("dropin","prior-scipy") else nk.signal_findpeaks
    for k in modes:
        with warnings.catch_warnings(record=True) as ws, context(k), setup(k):
            warnings.simplefilter("always")
            got=fn(k)(x,**kw)
        check(stock,(got,[(w.category.__name__,str(w.message)) for w in ws]))
    for j in range(25):
        for k in modes[j%len(modes):]+modes[:j%len(modes)]:
            with context(k),setup(k):
                run=fn(k)
                start=time.perf_counter()
                run(x,**kw)
                t[k].append(time.perf_counter()-start)
    res.append(dict(name=name,n=len(x),times=t))
print(json.dumps(res,indent=2))
