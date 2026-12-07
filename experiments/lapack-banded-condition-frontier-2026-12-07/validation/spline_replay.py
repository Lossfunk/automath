# Identical merged public API source in all runs, linked helpers from a pinned wheel.
import hashlib
import inspect
import json
import math
import os
import sys
import time
import warnings
from pathlib import Path

import numpy as np
import scipy
from scipy import interpolate
from scipy.interpolate import _bsplines as bs
from scipy.linalg import LinAlgWarning

root=Path(__file__).resolve().parent
variant=sys.argv[1]
assert 'tbcon' in inspect.getsource(interpolate.make_lsq_spline)
assert Path(bs.__file__).read_bytes()==(root/'bsplines.current.py').read_bytes()
saved=bs.get_lapack_funcs
capture=[]

def timed_lapack(names,*a,**kw):
    fs=saved(names,*a,**kw)
    def wrap(f):
        def call(*args,**kwargs):
            start=time.perf_counter();ret=f(*args,**kwargs)
            capture.append((f.__name__,float(ret[0]),int(ret[1]),1000*(time.perf_counter()-start)))
            return ret
        return call
    return tuple(wrap(f) if n in ('pbcon','tbcon') else f for n,f in zip(names,fs))
bs.get_lapack_funcs=timed_lapack
x=np.arange(108000,dtype=float)/360
y=(np.load(root/'ecg.dat')['ecg'].astype(float)-1024)/200
cases=[]
for n,stride,label in ((108000,4,'full_record_dense_knots'),(108000,512,'full_record_sparse_knots'),(2048,8,'short_record')):
    t=np.r_[np.repeat(x[0],4), x[stride:n-1:stride],np.repeat(x[n-1],4)]
    cases.append((x[:n],y[:n],t,label))
# Inputs for the merged source's "barely supported basis" warning regression.
rare_x=np.array([0.,.1,.2,.3,.5+1e-12]); rare_t=np.array([0.,0.,0.,0.,.5,1.,1.,1.,1.])
cases.append((rare_x,np.sin(2*np.pi*rare_x),rare_t,'existing_warning_fixture'))
def digest(array):
    return hashlib.sha256(np.asarray(array,dtype='<f8').tobytes()).hexdigest()
for inp,target,t,label in cases:
    for method in ('qr','norm-eq'):
        times=[]; est=[]; rec=[]
        reps=5 if label!='full_record_dense_knots' else 3
        for ii in range(reps+1):
            capture.clear()
            with warnings.catch_warnings(record=True) as w:
                warnings.simplefilter('always')
                start=time.perf_counter()
                b=interpolate.make_lsq_spline(inp,target,t,method=method)
                elapsed=1000*(time.perf_counter()-start)
            pred=b(inp)
            warn=[f'{q.category.__name__}: {q.message}' for q in w]
            assert len(capture)==1 and capture[0][2]==0, capture
            assert any(issubclass(q.category,LinAlgWarning) for q in w)==(label=='existing_warning_fixture'), (label,method,warn)
            if ii>0:
                times.append(elapsed);est.append(capture[0][3])
                rec.append((capture[0][1].hex(),digest(b.c),digest(pred),warn))
        assert all(r[1:]==rec[0][1:] for r in rec), (label,method)
        result={'variant':variant,'scipy':scipy.__version__,'case':label,'n':len(inp),
                'method':method,'coefficients':len(b.c),'whole_ms':float(np.median(times)),
                'condition_ms':float(np.median(est)), 'condition_hex':[r[0] for r in rec],
                'coef_sha256':rec[0][1],'prediction_sha256':rec[0][2],'warnings':rec[0][3]}
        print(json.dumps(result),flush=True)
