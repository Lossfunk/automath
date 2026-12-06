"""Audit mosaic against pixel-aligned source blocks, not just another threading mode."""
from pathlib import Path
import numpy as np
import rasterio as rio
from rasterio.windows import Window
with rio.open('mosaic-1.tif') as a, rio.open('mosaic-2.tif') as b:
    n=d1=d2=0; worst1=worst2=0.
    cover=[]
    for tile in sorted(Path('tiles').glob('*.tif')):
        with rio.open(tile) as src:
            x,y=(~a.transform)*(src.transform.c,src.transform.f)
            ix,iy=round(x),round(y)
            assert abs(x-ix)<1e-7 and abs(y-iy)<1e-7
            assert src.transform.a==a.transform.a and src.transform.e==a.transform.e
            cover.append((ix,iy,ix+src.width,iy+src.height))
            for _,w in src.block_windows():
                z=src.read(1,window=w)
                ww=Window(ix+w.col_off,iy+w.row_off,w.width,w.height)
                u,v=a.read(1,window=ww),b.read(1,window=ww)
                n+=z.size;d1+=np.count_nonzero(z!=u);d2+=np.count_nonzero(z!=v)
                worst1=max(worst1,float(np.max(np.abs(z-u))))
                worst2=max(worst2,float(np.max(np.abs(z-v))))
    assert len(cover)==9 and n==a.width*a.height
    for j,(x0,y0,x1,y1) in enumerate(cover):
        assert 0<=x0<x1<=a.width and 0<=y0<y1<=a.height
        for i0,j0,i1,j1 in cover[j+1:]:
            assert max(i0,x0)>=min(i1,x1) or max(j0,y0)>=min(j1,y1)
    print('source ground truth samples',n,'1 thread mismatches',d1,'max m',worst1,'2 threads mismatches',d2,'max m',worst2)
