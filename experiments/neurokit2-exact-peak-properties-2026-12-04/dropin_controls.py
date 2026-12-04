"""Check the non-monkeypatched prototype with all public filter styles."""
import itertools
import json
import warnings
import numpy as np
from replay import check, nk
from replacement import signal_findpeaks_exact

def outcome(f,x,kw):
    with warnings.catch_warnings(record=True) as ws:
        warnings.simplefilter("always")
        try:
            val=f(x,**kw)
        except (ValueError,TypeError) as e:
            return (type(e),str(e)), [(w.category.__name__,str(w.message)) for w in ws]
    return val, [(w.category.__name__,str(w.message)) for w in ws]

inputs=[np.array(v,dtype=d) for d in (np.float32,np.float64) for v in
        itertools.product(range(3),repeat=5)]
inputs += [np.ones(60), np.array([1.,2.,np.nan,4.,1.,2.,1.]), np.array([1,3,2,4,1]),[0,2,0,1,0]]
kwargs=[{},{"height_min":.7,"height_max":1.5},{"relative_height_min":.3},
        {"relative_median":True,"relative_height_max":1},
        {"relative_max":True,"relative_height_min":.15}]
for x in inputs:
    for kw in kwargs:
        a=outcome(nk.signal_findpeaks,x,kw)
        b=outcome(signal_findpeaks_exact,x,kw)
        if isinstance(a[0],tuple):
            assert a==b, (x,kw,a,b)
        else:
            check(a,b)
print(json.dumps(dict(conditions=len(inputs)*len(kwargs),
                      checks="dict fields/dtypes/values/NaNs or matching exception; warning types/messages")))
