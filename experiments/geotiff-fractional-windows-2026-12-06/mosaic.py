from pathlib import Path
import numpy as np
import rasterio as rio
from rasterio.merge import merge
tiles=sorted(Path('tiles').glob('*.tif'))
assert len(tiles)==9
print('Rasterio',rio.__version__,'GDAL',rio.__gdal_version__,flush=True)
for threads in ('1','2'):
    with rio.Env(GDAL_NUM_THREADS=threads):
        merge(tiles,dst_path=f'mosaic-{threads}.tif',mem_limit=64,
              dst_kwds={'tiled':True,'blockxsize':256,'blockysize':256})
    print('merged',threads,flush=True)
with rio.open('mosaic-1.tif') as a,rio.open('mosaic-2.tif') as b:
    n=0;d=0;m=0.
    for _,win in a.block_windows():
        x,y=a.read(1,window=win),b.read(1,window=win)
        n+=x.size;d+=np.count_nonzero(x!=y)
        m=max(m,float(np.max(np.abs(x-y))))
    print('shape',a.shape,'differences',d,'of',n,'fraction',d/n,'max_m',m)
