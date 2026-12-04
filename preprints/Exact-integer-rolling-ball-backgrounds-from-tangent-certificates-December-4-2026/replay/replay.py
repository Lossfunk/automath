import hashlib
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter
import numpy as np
from PIL import Image
from skimage import restoration, __version__ as ski_version
from tifffile import imread

threads=int(sys.argv[1]) if len(sys.argv)>1 else 4
reps=int(sys.argv[2]) if len(sys.argv)>2 else 3
fixtures={}
for f in ('coins','camera','cell'):
    a=np.asarray(Image.open(f+'.png'))
    assert a.ndim==2 and a.dtype==np.uint8, (f,a.shape,a.dtype)
    fixtures[f]=a
fixtures['cells3d_z30']=imread('cells3d.tif')[30,1]
print('scikit-image',ski_version,'numpy',np.__version__,'threads',threads,'reps',reps,flush=True)
for f,a in fixtures.items():
    with open(f+'.bin','wb') as out:
        out.write(np.asarray(a.shape,dtype='<i4').tobytes())
        out.write(np.asarray(a,dtype='<u2').tobytes())
    for r in (15,45,100,160) if f in ('coins','cells3d_z30') else (100,):
        t = [0]
        for i in range(reps):
            stamp=perf_counter()
            stock=restoration.rolling_ball(a,radius=r,workers=threads)
            stamp=perf_counter()-stamp
            if i==0: t.clear()
            t.append(stamp*1000)
        print(f, a.shape, a.dtype, 'radius',r,'stock median ms',np.median(t),flush=True)
        subprocess.run(['./ball',str(threads),f+'.bin',str(r),str(reps),'out.bin'],check=True)
        actual = np.fromfile('out.bin',dtype='<u2').reshape(a.shape)
        assert np.array_equal(actual,stock), (f,r,np.max(np.abs(actual.astype(int)-stock.astype(int))))
        print('stock exact', hashlib.sha256(actual.tobytes()).hexdigest(),flush=True)
