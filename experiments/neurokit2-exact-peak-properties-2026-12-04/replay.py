"""Exact output checks and whole-call timing for sorted NeuroKit2 peak bases."""
import argparse
import collections
from contextlib import contextmanager
from ctypes import CDLL, c_size_t, c_void_p
import hashlib
import importlib
import itertools
import json
import os
from pathlib import Path
import platform
import time
import warnings
import neurokit2 as nk
import numpy as np
import pandas as pd
import scipy
import scipy.signal as sig
import scipy.signal._peak_finding as spi

native = CDLL(str(Path(__file__).resolve().with_name("neighbors.so"))).neighbors
native.argtypes = [c_void_p,c_size_t,c_void_p,c_size_t,c_void_p,c_void_p]
native.restype = None
mod = importlib.import_module("neurokit2.signal.signal_findpeaks")
original = (mod._signal_findpeaks_findbase, mod._signal_findpeaks_scipy, mod._signal_findpeaks_distances)
modes = ("stock", "reuse", "search", "merge", "search_reuse", "merge_reuse", "search_reuse_dist", "merge_reuse_dist")

def nullable(v):
    # Match find_closest return dtypes: int if all neighbors exist, float for NaNs or empty.
    if not len(v): return np.empty(0, dtype=np.float64)
    missing = v < 0
    if not missing.any(): return v
    x = v.astype(np.float64)
    x[missing] = np.nan
    return x

def lookup(peaks, valleys, how):
    peaks = np.ascontiguousarray(peaks, dtype=np.intp)
    valleys = np.ascontiguousarray(valleys, dtype=np.intp)
    if how == "merge":
        l, r = np.empty_like(peaks), np.empty_like(peaks)
        native(peaks.ctypes.data,peaks.size,valleys.ctypes.data,valleys.size,l.ctypes.data,r.ctypes.data)
    else:
        a = np.searchsorted(valleys,peaks,side="left")
        b = np.searchsorted(valleys,peaks,side="right")
        padded = np.concatenate(([-1],valleys,[-1])).astype(np.intp,copy=False)
        l, r = padded[a], padded[b+1]
    return nullable(l), nullable(r)

def prop_reuse(signal):
    peaks, _ = sig.find_peaks(signal)
    distances = mod._signal_findpeaks_distances(peaks)
    data = sig.peak_prominences(signal, peaks)
    if np.any(data[0]==0): # Preserve potential duplicate warnings on extraordinary input.
        w = sig.peak_widths(signal, peaks, rel_height=.5)[0]
    else:
        w = sig.peak_widths(signal, peaks, rel_height=.5, prominence_data=data)[0]
    return {"Peaks":peaks,"Distance":distances,"Height":data[0],"Width":w}

def distance_fast(p):
    if len(p) <= 2: return np.full(len(p),np.nan)
    d=np.abs(np.diff(p))
    return np.concatenate((d[:1],np.minimum(d[:-1],d[1:]),d[-1:])).astype(np.float64)

@contextmanager
def operator(mode):
    # Benchmark harness only. Patches are scoped and not thread-safe.
    out=None
    def bases(peaks, signal, what="onset"):
        nonlocal out
        if out is None:
            v=sig.find_peaks(-1*signal)[0]
            out=lookup(peaks,v,"merge" if mode.startswith("merge") else "search")
        return out[0 if what=="onset" else 1]

    if mode.startswith(("search", "merge")): mod._signal_findpeaks_findbase=bases
    if "reuse" in mode: mod._signal_findpeaks_scipy=prop_reuse
    if "_dist" in mode: mod._signal_findpeaks_distances=distance_fast
    try:
        yield
    finally:
        mod._signal_findpeaks_findbase,mod._signal_findpeaks_scipy,mod._signal_findpeaks_distances=original

def capture(x,kw,mode):
    with warnings.catch_warnings(record=True) as ws:
        warnings.simplefilter("always")
        with operator(mode):
            y=nk.signal_findpeaks(x,**kw)
    return y,[(w.category.__name__,str(w.message)) for w in ws]

def check(a,b):
    xa,wa=a; xb,wb=b
    assert wa==wb, (wa,wb)
    assert xa.keys()==xb.keys(), (xa.keys(),xb.keys())
    for k in xa:
        assert xa[k].dtype==xb[k].dtype and np.array_equal(xa[k],xb[k],equal_nan=True),(k,xa[k],xb[k])

def timed(label,x,kw,reps):
    ref=capture(x,kw,"stock")
    for mode in modes[1:]:
        check(ref,capture(x,kw,mode))
    times=collections.defaultdict(list)
    for trial in range(reps):
        for mode in modes[trial%len(modes):]+modes[:trial%len(modes)]:
            with operator(mode):
                t=time.perf_counter()
                nk.signal_findpeaks(x,**kw)
                times[mode].append(time.perf_counter()-t)
    return dict(label=label,n=len(x),kw=kw,checks="keys,dtypes,values,NaNs,warnings",
                peaks=len(ref[0]["Peaks"]),troughs=len(sig.find_peaks(-x)[0]),seconds=times)

def read_ltdb():
    # WFDB format 212: two signed little-endian 12-bit samples per three bytes.
    f=Path("14046.hea").read_text().splitlines()
    assert f[0].split()[:3] == ["14046","2","128"]
    assert f[1].split()[:2] == ["14046.dat","212"]
    n=128*600
    with open("14046.dat","rb") as stream:
        data=np.frombuffer(stream.read(3*n),np.uint8).astype(np.int32).reshape(n,3)
    v=data[:,0] + ((data[:,1]&15)<<8)
    v=np.where(v>=2048,v-4096,v)
    assert v[0]==32 and (v!=-2048).all()
    return v.astype(np.float64)

def controls():
    rng=np.random.default_rng(229)
    pool=[]
    for n in range(1,7):
        pool.extend(np.array(t,dtype=np.float64) for t in itertools.product(range(3),repeat=n))
    for n in (20,51,200):
        pool.extend(rng.integers(-3,4,size=n).astype(np.float64) for _ in range(20))
    pool.extend([np.array([1.,0.,1.,np.nan,0.,1.,0.]),np.array([1.,0.,np.inf,0.,1.]),
                 np.array([0.,1.,1.,0.]), np.array([0.,1.,0.,1.,0.])])
    # Exhaustive short signals exercise ties, disjoint peaks/troughs, and missing sides.
    for n,x in enumerate(pool):
        for kw in ({}, {"height_min":1.5}) if n%7==0 else ({},):
            ref=capture(x,kw,"stock")
            for mode in modes[1:]: check(ref,capture(x,kw,mode))
    # Strict ties and duplicates are also tested directly, outside the signal API.
    for _ in range(300):
        q=np.sort(rng.integers(0,20,rng.integers(0,40)))
        v=np.sort(rng.integers(0,20,rng.integers(0,40)))
        good=lambda arr: np.asarray([f(a) if len(a) else np.nan for a,f in arr])
        expected=(good([(v[v<i],max) for i in q]),good([(v[v>i],min) for i in q]))
        for mode in ("merge","search"):
            assert all(np.array_equal(a,b,equal_nan=True) for a,b in zip(lookup(q,v,mode),expected))
    return dict(signal_controls=len(pool),strict_neighbor_controls=300,modes=list(modes))

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument("suite",choices=["controls","example","ecg","ltdb"])
    p.add_argument("--reps",type=int,default=5)
    a=p.parse_args()
    if a.suite=="controls": print(json.dumps(controls())); raise SystemExit
    x=(np.load("ecg.dat")["ecg"].astype(np.float64)-1024)/200.
    items=[("SciPy ECG full",x,{})]
    source="ecg.dat"
    if a.suite=="example": items=[("SciPy ECG first 1000",x[:1000],{"relative_height_min":k}) for k in (0,1)]
    if a.suite=="ltdb": items=[("PhysioNet LTDB 14046 ECG1 first 10 minutes",read_ltdb(),{})]; source="14046.dat"
    out=dict(python=platform.python_version(),numpy=np.__version__,pandas=pd.__version__,scipy=scipy.__version__,
             neurokit2=nk.__version__,cpu=os.sched_getaffinity(0).pop(),sha256=hashlib.sha256(Path(source).read_bytes()).hexdigest(),
             cases=[timed(name,x,kw,a.reps) for name,x,kw in items])
    print(json.dumps(out,indent=2))
