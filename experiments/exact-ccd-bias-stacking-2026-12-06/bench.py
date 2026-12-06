from pathlib import Path
import sys, argparse, ctypes as C, resource, time, warnings
from contextlib import ExitStack
import numpy as np
import ccdproc
from astropy.io import fits
from astropy.nddata import CCDData,StdDevUncertainty
from astropy.wcs import FITSFixedWarning

def readlist(src,kind):
    found=[]
    for p in sorted(Path(src).rglob("*.fits"))+sorted(Path(src).rglob("*.fit")):
        if p.name.startswith("."): continue
        with fits.open(p, memmap=False) as f:
            h=f[0].header
            if int(h.get("NAXIS",0))!=2:continue
            x=h.get("IMAGETYP","").upper()
            if x==kind.upper():
                found.append(p)
    if len(found)<2: raise ValueError(f"Need bias stack: {found}")
    return found

def headers(files):
    shapes=[]
    for p in files:
        if p.suffix.lower() not in {'.fit','.fits'}:
            raise ValueError("uncompressed FITS only")
        with fits.open(p,memmap=False) as f:
            if len(f)!=1: raise ValueError("expect one primary HDU, no extension masks")
            h=f[0].header
            if h['NAXIS']!=2 or h['BITPIX']!=16 or 'BLANK' in h or h.get("BSCALE",1)!=1:
                raise ValueError("16-bit finite integer image required")
            if h.get("BZERO",0)!=32768: raise ValueError("expect unsigned 16-bit image")
            u=h.get('BUNIT','adu').strip().lower()
            if u not in {'adu',''}:raise ValueError(f"unexpected unit {u}")
            shapes.append((h['NAXIS2'],h['NAXIS1']))
    if len(set(shapes))!=1 or not 1<=len(files)<=512:raise ValueError("shape/count guard")
    return shapes[0]

def to_tile(h,a,b):
    data=h[0].section[a:b,:]
    if data.dtype.kind!='u' or data.dtype.itemsize!=2:
        raise ValueError(f"expected unsigned 16bit after scaling, got {data.dtype}")
    return np.ascontiguousarray(data,dtype=np.uint16)

def stack(files,mode,step,k,limit,return_meta=False,sink=None,cache_input=False):
    if not isinstance(k,int) or not 0<=k<=8 or step<1:raise ValueError("invalid threshold or tile")
    h,w=headers(files)
    n=len(files)
    if mode in ('stock','unbounded'):
        result=ccdproc.combine(list(map(str,files)),method='average',
                               mem_limit=(limit if mode=='stock' else 4e9),unit='adu',
                               sigma_clip=bool(k),sigma_clip_low_thresh=k,sigma_clip_high_thresh=k,
                               sigma_clip_func='mean',sigma_clip_dev_func='std')
        if return_meta:return result
        return result.data,result.uncertainty.array,result.mask
    if sink is None:
        data=np.empty((h,w),np.float64)
        unc=np.empty_like(data)
        mask=np.empty((h,w),np.bool_)
    if mode in ('exact','cpp_welford'):
        lib=C.CDLL(str(Path(__file__).resolve().with_name('moment.so')))
        i64=np.ctypeslib.ndpointer(dtype=np.int64,flags='C')
        i16=np.ctypeslib.ndpointer(dtype=np.uint16,flags='C')
        f64=np.ctypeslib.ndpointer(dtype=np.float64,flags='C')
        mask_t=np.ctypeslib.ndpointer(dtype=np.bool_,flags='C')
        lib.add.argtypes=[i16,i64,i64,C.c_int64]
        lib.kept.argtypes=[i16,i64,i64,C.c_int64,i64,i64,i64,C.c_int64]
        lib.emit.argtypes=[i64,i64,i64,C.c_int64,C.c_int64,f64,f64,mask_t]
        lib.add.restype=lib.kept.restype=lib.emit.restype=None
        lib.wupdate.argtypes=[i16,f64,f64,C.c_double,C.c_int64]
        lib.wkept.argtypes=[i16,f64,f64,f64,f64,i64,C.c_int64]
        lib.wemit.argtypes=[f64,f64,i64,C.c_int64,C.c_int64,f64,f64,mask_t]
        lib.wupdate.restype=lib.wkept.restype=lib.wemit.restype=None
    with ExitStack() as ctx:
        opened=[ctx.enter_context(fits.open(p,memmap=False)) for p in files]
        for a in range(0,h,step):
            b=min(a+step,h)
            shape=(b-a,w)
            z=(b-a)*w
            if sink is None: aa,uu,mm=data[a:b],unc[a:b],mask[a:b]
            else: aa,uu,mm=np.empty(shape),np.empty(shape),np.empty(shape,np.bool_)

            # Optional bounded cache avoids re-decoding/re-reading a tile during clipping.
            tiles=[to_tile(p,a,b) for p in opened] if cache_input and k and 2*n*z<=8*2**20 else None
            def each():
                return iter(tiles) if tiles is not None else (to_tile(p,a,b) for p in opened)
            if mode=='bands':
                obj=ccdproc.Combiner([CCDData(tile,unit='adu') for tile in each()])
                if k:obj.sigma_clipping(low_thresh=k,high_thresh=k,func='mean',dev_func='std')
                res=obj.average_combine()
                aa[:]=res.data
                uu[:]=res.uncertainty.array
                mm[:]=res.mask
                del res,obj
            elif mode=='exact':
                s=np.zeros(shape,np.int64);q=np.zeros_like(s)
                for tile in each():
                    lib.add(tile,s,q,z)
                if k:
                    sums=np.zeros_like(s); sq=np.zeros_like(s); m=np.zeros_like(s)
                    cut=k*k*(n*q-s*s)
                    for tile in each():
                        lib.kept(tile,s,cut,n,sums,sq,m,z)
                    lib.emit(sums,sq,m,0,z,aa,uu,mm)
                else:
                    lib.emit(s,q,s,n,z,aa,uu,mm)
            elif mode=='cpp_welford':
                avg=np.zeros(shape);dev=np.zeros_like(avg)
                for j,tile in enumerate(each(),1):
                    lib.wupdate(tile,avg,dev,1./j,z)
                cnt=np.zeros(shape,np.int64)
                if k:
                    avg2=np.zeros_like(avg); dev2=np.zeros_like(dev)
                    sd=k*np.sqrt(dev/n)
                    lo,hi=avg-sd,avg+sd
                    for tile in each():
                        lib.wkept(tile,lo,hi,avg2,dev2,cnt,z)
                    lib.wemit(avg2,dev2,cnt,0,z,aa,uu,mm)
                else:
                    lib.wemit(avg,dev,cnt,n,z,aa,uu,mm)
            elif mode=='welford':
                mean=np.zeros(shape,np.float64); xx=np.zeros_like(mean)
                for j,x in enumerate(each(),1):
                    delta=x-mean
                    mean+=delta/j
                    xx+=delta*(x-mean)
                if k:
                    sd=np.sqrt(xx/n)
                    counts=np.zeros(shape,np.int64); mu=np.zeros(shape); ss=np.zeros(shape)
                    for x in each():
                        select=(x>=mean-k*sd)&(x<=mean+k*sd)
                        counts+=select
                        delta=np.where(select,x-mu,0.)
                        mu+=delta/np.maximum(counts,1)
                        ss+=delta*np.where(select,x-mu,0.)
                    with np.errstate(invalid='ignore',divide='ignore'):
                        aa[:]=np.where(counts,mu,np.nan)
                        uu[:]=np.sqrt(ss)/counts
                    mm[:]=counts==0
                else:
                    aa[:]=mean
                    uu[:]=np.sqrt(xx)/n
                    mm[:]=False
            else:
                raise ValueError(mode)
            if sink is not None:sink(a,aa,uu,mm)
    if sink is None:return data,unc,mask

def run(args):
    files=readlist(args.source,args.kind)
    if args.number:files=files[:args.number]
    print('files',*[p.name for p in files],flush=True)
    warnings.filterwarnings('ignore',category=FITSFixedWarning)
    t=time.perf_counter()
    arr=stack(files,args.mode,args.rows,args.sigma,args.mem)
    took=time.perf_counter()-t
    print(args.mode,args.sigma,args.rows,len(files),arr[0].shape,
          round(took,4),'seconds',round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024,1),'MiB',
          'median/unc med',float(np.median(arr[0])),float(np.median(arr[1])),'mask count',np.count_nonzero(arr[2]),flush=True)
    if args.out:
        np.savez(args.out,data=arr[0],unc=arr[1],mask=arr[2])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('source')
    p.add_argument('mode',choices=['stock','unbounded','bands','exact','welford','cpp_welford'])
    p.add_argument('--kind',default='BIAS')
    p.add_argument('--number',type=int)
    p.add_argument('--mem',type=int,default=50000000)
    p.add_argument('--rows',type=int,default=64)
    p.add_argument('--sigma',type=int,choices=range(9),default=0)
    p.add_argument('--out')
    run(p.parse_args())
