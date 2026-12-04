"""Read-only drop-in experiment for NeuroKit2 0.3.0, not an upstream patch."""
import importlib
import neurokit2 as nk
import numpy as np
import scipy.signal as sig

_stock = importlib.import_module("neurokit2.signal.signal_findpeaks")

def _bases(peaks, valleys):
    padded = np.concatenate(([-1],valleys,[-1])).astype(np.intp,copy=False)
    def nullable(x):
        if not len(x):
            return np.empty(0,dtype=np.float64)
        bad = x < 0
        if not bad.any():
            return x
        answer = x.astype(np.float64)
        answer[bad] = np.nan
        return answer
    return (nullable(padded[np.searchsorted(valleys,peaks,side="left")]),
            nullable(padded[np.searchsorted(valleys,peaks,side="right")+1]))

def _dist(p):
    if len(p)<=2:
        return np.full(len(p),np.nan)
    d=np.abs(np.diff(p))
    return np.concatenate((d[:1],np.minimum(d[:-1],d[1:]),d[-1:])).astype(np.float64)

def signal_findpeaks_exact(
    signal,height_min=None,height_max=None,relative_height_min=None,
    relative_height_max=None,relative_mean=True,relative_median=False,relative_max=False,
):
    if (nk.__version__!="0.3.0" or type(signal) is not np.ndarray or signal.ndim!=1
            or signal.dtype not in (np.dtype("float64"),np.dtype("float32"))
            or not np.isfinite(signal).all()):
        return nk.signal_findpeaks(signal,height_min,height_max,relative_height_min,
                                   relative_height_max,relative_mean,relative_median,relative_max)
    p=sig.find_peaks(signal)[0]
    props=sig.peak_prominences(signal,p)
    if np.any(props[0]==0):
        widths=sig.peak_widths(signal,p,rel_height=0.5)[0]
    else:
        widths=sig.peak_widths(signal,p,rel_height=0.5,prominence_data=props)[0]
    # The two filters consult only Height and index every property identically.
    info={"Peaks":p,"Distance":_dist(p),
          "Height":props[0],"Width":widths}
    info=_stock._signal_findpeaks_keep(info,what="Height",above=height_min,
                                       below=height_max,relative_mean=False)
    info=_stock._signal_findpeaks_keep(info,what="Height",above=relative_height_min,
                                       below=relative_height_max,relative_mean=relative_mean,
                                       relative_median=relative_median,relative_max=relative_max)
    p=info["Peaks"]
    info["Distance"]=_dist(p)
    info["Onsets"],info["Offsets"]=_bases(p,sig.find_peaks(-1*signal)[0])
    return info
