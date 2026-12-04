import hashlib
import subprocess
import sys
from time import perf_counter
import numpy as np
from skimage.restoration import rolling_ball
from tifffile import imread
n=int(sys.argv[1]) if len(sys.argv)>1 else 4
z=imread('cells3d.tif')[22:38,1,64:160,64:160]
assert z.shape==(16,96,96) and z.dtype==np.uint16
with open('volume.bin','wb') as f:
    f.write(np.asarray(z.shape,dtype='<i4').tobytes())
    f.write(np.asarray(z,dtype='<u2').tobytes())
for r in (12,24):
    t=[]
    for _ in range(3):
        now=perf_counter()
        a=rolling_ball(z,radius=r,workers=n)
        t.append((perf_counter()-now)*1000)
    print('stock volume',z.shape,r,np.median(t),flush=True)
    subprocess.run(['./volume',str(n),'volume.bin',str(r),'3','outvol.bin'],check=True)
    b=np.fromfile('outvol.bin',dtype='<u2').reshape(z.shape)
    assert np.array_equal(a,b)
    print('stock exact',hashlib.sha256(b.tobytes()).hexdigest(),flush=True)
