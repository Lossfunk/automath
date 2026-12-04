import ctypes
import hashlib
import json
import os
from pathlib import Path
import resource
import statistics
import sys
from time import perf_counter
import numpy as np
from PIL import Image
from skimage.restoration import rolling_ball
from skimage import __version__
from tifffile import imread
from support import bounded_ball, bounded_rolling_ball

lib=ctypes.CDLL(str(Path(__file__).parent.resolve()/"native.so"))
for fun in (lib.native32,lib.native64):
    fun.argtypes=[ctypes.c_void_p]*3+[ctypes.c_int]*7
    fun.restype=None

def native(a,r,contrast,n):
    k=bounded_ball(a,r,contrast)
    dtype=np.float32 if a.dtype==np.float32 else np.float64
    x=np.ascontiguousarray(a,dtype=dtype)
    k=k.astype(dtype,copy=False)
    k=k[tuple(i//2 for i in k.shape)]-k
    k[np.isneginf(k)]=np.inf
    y=np.empty_like(x)
    f=lib.native32 if dtype==np.float32 else lib.native64
    f(x.ctypes.data,y.ctypes.data,k.ctypes.data,*x.shape,*(i//2 for i in k.shape),n)
    return y.astype(a.dtype,copy=False),k.size

def sample(kind):
    if kind=="issue":
        return np.random.default_rng(7423).random((200,582,3))
    if kind=="rgb":
        return np.asarray(Image.open('astronaut.png'))[105:305,55:355,:3]
    if kind=="thin":
        return imread("cells3d.tif")[25:28,1,64:160,64:160].transpose(1,2,0)
    if kind=="thick":
        return imread("cells3d.tif")[20:36,1,64:144,64:144].transpose(1,2,0)
    raise ValueError(kind)

def run(kind,r,mode,n,reps):
    a=sample(kind)
    baseline=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    times=[]
    count=0
    for i in range(reps):
        t=perf_counter()
        if mode=="stock":
            out=rolling_ball(a,radius=r,workers=n)
            count=(2*int(np.ceil(r))+1)**a.ndim
        elif mode in ("shape","contrast"):
            k=bounded_ball(a,r,contrast=mode=="contrast")
            count=k.size
            out=rolling_ball(a,kernel=k,workers=n)
        else:
            out,count=native(a,r,mode=="native-contrast",n)
        times.append((perf_counter()-t)*1000)
    data=np.ascontiguousarray(out).tobytes()
    print(json.dumps(dict(version=__version__,kind=kind, radius=r, mode=mode, workers=n, reps=reps,
      shape=list(a.shape), dtype=str(a.dtype), grid=count, median_ms=statistics.median(times),
      peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, before_rss_kib=baseline,
      sha256=hashlib.sha256(data).hexdigest())),flush=True)

def test():
    rng=np.random.default_rng(64822)
    for i in range(160):
        sz=tuple(int(t) for t in rng.integers(1,12,3))
        dtype=(np.float64,np.float32,np.uint8,np.uint16)[i%4]
        r=float(rng.integers(0,16))+(0.5 if i%3==0 else 0.0)
        a=(rng.random(sz)*(1 if i%7 else 250)).astype(dtype)
        if np.issubdtype(dtype,np.integer):
            a=rng.integers(0,256 if i%4==2 else 65536,sz,dtype=dtype)
        if i%11==0: a.fill(0)
        x=rolling_ball(a,radius=r,workers=1)
        for mode in (False,True):
            y=bounded_rolling_ball(a,r,contrast=mode)
            z,_=native(a,r,mode,1)
            if x.tobytes()!=y.tobytes() or x.tobytes()!=z.tobytes():
                raise AssertionError((i,sz,dtype,r,mode,np.max(abs(x.astype(float)-y))))
    a=np.array([[[-0.,1.,2.],[-3.,4.,5.]]])
    # Preserve signed-zero byte identity for this explicit mixed-sign example.
    for r in (0,1,4):
        x=rolling_ball(a,radius=r,workers=1)
        for m in (False,True):
            assert x.tobytes()==bounded_rolling_ball(a,r,m).tobytes()
    print("160 exact randomized array checks and signed zero controls passed")
if __name__=="__main__":
    if sys.argv[1]=="test":test()
    else:
        k,r,m,n,i=sys.argv[1:]
        run(k,float(r),m,int(n),int(i))
