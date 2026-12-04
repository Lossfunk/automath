"""Drop-in kernel builder for finite grayscale arrays and the stock sphere."""
import math
import numpy as np
from skimage.restoration import rolling_ball

def bounded_ball(image, radius, contrast=False):
    a=np.asarray(image)
    if a.ndim<1 or any(n==0 for n in a.shape) or not np.isfinite(radius) or radius<0:
        raise ValueError("expected a nonempty image and a finite nonnegative radius")
    sc=int(math.ceil(radius))
    axes=[min(sc,n-1) for n in a.shape]
    if contrast:
        if a.dtype not in (np.dtype("float64"),np.dtype("float32"),np.dtype("uint8"),np.dtype("uint16")):
            raise TypeError("contrast clipping only tested for float32/64 and uint8/16")
        dt=np.float32 if a.dtype==np.float32 else np.float64
        lower=dt(np.min(a))
        upper=dt(np.max(a))
        if not np.isfinite(lower) or not np.isfinite(upper):
            raise ValueError("contrast clipping requires finite samples")
        r=dt(radius)
        def excluded(k):
            if k>radius:
                return True
            # Same sqrt->dtype->subtraction->addition order as the stock call.
            penalty=r-dt(np.sqrt(max(radius**2-k*k,0.0)))
            return (lower+penalty)>upper
        lo,hi=0,sc+1
        while hi-lo>1:
            mid=(lo+hi)//2
            if excluded(mid): hi=mid
            else: lo=mid
        axes=[min(n,lo) for n in axes]
    d2=np.zeros(tuple(2*n+1 for n in axes),dtype=np.float64)
    for k,n in enumerate(axes):
        shape=[1]*a.ndim
        shape[k]=2*n+1
        v=np.arange(-n,n+1,dtype=np.float64).reshape(shape)
        d2+=v*v
    out=np.sqrt(np.clip(radius**2-d2,0,None))
    out[np.sqrt(d2)>radius]=np.inf
    return out

def bounded_rolling_ball(image, radius, contrast=False, workers=1):
    return rolling_ball(image,kernel=bounded_ball(image,radius,contrast),workers=workers)
