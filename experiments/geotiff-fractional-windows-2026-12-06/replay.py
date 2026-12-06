"""Native GDAL band/dataset and Rasterio row selection; no external data."""
from pathlib import Path
import ctypes as C
import sys
import numpy as np
import rasterio as rio
from rasterio.windows import Window

class Extra(C.Structure):
    _fields_=[('version',C.c_int),('resample',C.c_int),('progress',C.c_void_p),('ctx',C.c_void_p),('floating',C.c_int)] + [(k,C.c_double) for k in ('x','y','w','h')] + [('only_scale',C.c_int),('operate_in_buf',C.c_int)]
lib = C.CDLL(sys.argv[1] if len(sys.argv)>1 else str(next((Path(rio.__file__).parent.parent/'rasterio.libs').glob('libgdal*.so*'))))
I,P,S = C.c_int,C.c_void_p,C.c_int64
def bind(name,ret,*types):
    f=getattr(lib,name);f.restype=ret;f.argtypes=types;return f
get=bind('GDALVersionInfo',C.c_char_p,C.c_char_p)
opt=bind('CPLSetConfigOption',None,C.c_char_p,C.c_char_p)
op=bind('GDALOpen',P,C.c_char_p,I)
rb=bind('GDALGetRasterBand',P,P,I)
close=bind('GDALClose',None,P)
bandio=bind('GDALRasterIOEx',I,P,I,I,I,I,I,P,I,I,I,S,S,C.POINTER(Extra))
dsio=bind('GDALDatasetRasterIOEx',I,P,I,I,I,I,I,P,I,I,I,I,C.POINTER(I),S,S,S,C.POINTER(Extra))
lib.GDALAllRegister()
version=get(b'RELEASE_NAME').decode()
abi=3 if tuple(map(int,version.split('.')[:2]))>=(3,13) else 2
print('Direct GDAL',version,'Rasterio',rio.__version__,rio.__gdal_version__,flush=True)
path=Path('ramp.tif')
r=np.broadcast_to(np.arange(128,dtype='uint16')[:,None],(128,128))
with rio.open(path,'w',driver='GTiff',height=128,width=128,count=1,dtype=r.dtype,nodata=31,tiled=True,blockxsize=32,blockysize=32,compress='deflate',transform=rio.transform.from_origin(8,47,1/3600,1/3600)) as a:
    a.write(r,1)
ref=r[32:96]
def sample(mode,threads,offset,length,buf,ix,il):
    opt(b'GDAL_NUM_THREADS',str(threads).encode())
    a=op(bytes(path),0)
    assert a
    out=np.zeros((buf,128),dtype='uint16')
    e=Extra(abi,0,None,None,1,0.,offset,128.,length,0,1)
    args=(0,0,ix,128,il,out.ctypes.data,128,buf,2)
    if mode=='band': rc=bandio(rb(a,1),*args,2,256,C.byref(e))
    else: rc=dsio(a,*args,1,C.byref(I(1)),2,256,0,C.byref(e))
    assert rc==0
    close(a)
    return out
for t in (1,2):
    for mode in ('band','dataset'):
        for label, off, length, buf, ix, il in [('fractional',32-3e-12,64,64,31,64),('aligned',32,64,64,32,64),('decimated',1-5e-9,2,1,0,2),('snapped decimation',1,2,1,1,2)]:
            a=sample(mode,t,off,length,buf,ix,il)
            print(t,mode,label,int(a[0,0]),int(a[-1,-1]),'mismatch',np.count_nonzero(a!=ref) if buf==64 else '-')
    with rio.Env(GDAL_NUM_THREADS=str(t)),rio.open(path) as a:
        data=a.read(1,window=Window(0,32-3e-12,128,64))
        aligned=a.read(1,window=Window(0,32,128,64))
        masks=a.read_masks(1,window=Window(0,32-3e-12,128,64))
        decimated=[int(a.read(1,window=Window(0,off,128,2),out_shape=(1,128))[0,0]) for off in (1-5e-9,1)]
        print(t,'rasterio decimation raw/rounded',decimated)
        print(t,'rasterio',int(data[0,0]),int(data[-1,-1]),'mismatch',np.count_nonzero(data!=ref),'aligned',np.count_nonzero(aligned!=ref),'invalid mask samples',np.count_nonzero(masks==0))
