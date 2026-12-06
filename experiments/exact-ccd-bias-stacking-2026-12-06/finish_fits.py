"""Experimental bounded-memory FITS writer for the explicitly guarded benchmark."""
import argparse, os, time, resource, tempfile, warnings
from pathlib import Path
import numpy as np
from astropy.io import fits
from astropy.nddata import CCDData,StdDevUncertainty
from astropy.wcs import FITSFixedWarning
from bench import readlist,headers,stack

def write_exact(files,path,rows,k,mode="exact",cache_input=False):
    h,w=headers(files)
    header=fits.getheader(files[0])
    for key in ("BZERO","BSCALE","BLANK","CHECKSUM","DATASUM","BSCALE","BUNIT"):
        header.remove(key,ignore_missing=True,remove_all=True)
    header["NCOMBINE"]=len(files)
    template=CCDData(np.zeros((1,1)),unit="adu",meta=header,
                    mask=np.zeros((1,1),dtype=bool),
                    uncertainty=StdDevUncertainty(np.zeros((1,1)))).to_hdu()
    typ={'PRIMARY': np.dtype('>f8'),'MASK':np.dtype('u1'),'UNCERT':np.dtype('>f8')}
    keys=list(typ)
    assert set(i.name for i in template)==set(keys)
    with tempfile.NamedTemporaryFile(dir=Path(path).parent,prefix=".bias-stack-",delete=False) as f:
        temp=f.name
    try:
        with open(temp,"r+b",buffering=0) as fd:
            offsets={}
            for hdu in template:
                hdr=hdu.header.copy()
                hdr['NAXIS1']=w; hdr['NAXIS2']=h
                assert hdr['NAXIS']==2 and hdr['BITPIX']==(8 if hdu.name=='MASK' else -64)
                fd.write(hdr.tostring().encode("ascii"))
                offsets[hdu.name]=fd.tell()
                sz=h*w*typ[hdu.name].itemsize
                fd.seek(int((sz+2879)//2880*2880),os.SEEK_CUR)
            fd.truncate(fd.tell())
            def pipe(row,data,unc,mask):
                for key,a in zip(('PRIMARY','UNCERT','MASK'),(data,unc,mask)):
                    x=a.astype(typ[key],copy=False)
                    pos=offsets[key]+row*w*typ[key].itemsize
                    raw=memoryview(x).cast('B')
                    while len(raw):
                        count=os.pwrite(fd.fileno(),raw,pos)
                        if count<=0:raise OSError("short write")
                        pos+=count;raw=raw[count:]
            stack(files,mode,rows,k,50000000,sink=pipe,cache_input=cache_input)
            os.fsync(fd.fileno())
        os.replace(temp,path)
    finally:
        if os.path.exists(temp):os.unlink(temp)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument("folder")
    p.add_argument("mode",choices=["exact","bands","cpp_welford","stock","unbounded"])
    p.add_argument("--sigma",type=int,choices=[0,2],default=0)
    p.add_argument("--rows",type=int,default=128)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--cache-input",action="store_true")
    args=p.parse_args()
    warnings.filterwarnings('ignore',category=FITSFixedWarning)
    sources=readlist(args.folder,'BIAS')
    t=time.perf_counter()
    if args.mode in ("exact","bands","cpp_welford"):
        write_exact(sources,args.out,args.rows,args.sigma,mode=args.mode,cache_input=args.cache_input)
    else:
        out=stack(sources,args.mode,args.rows,args.sigma,50000000,return_meta=True)
        out.write(args.out,overwrite=True)
        with args.out.open("rb") as fd:os.fsync(fd.fileno())
    spent=time.perf_counter()-t
    print(args.mode,args.rows,args.sigma,'seconds',round(spent,5),'peak MiB',
          round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**10,1),
          'output bytes',args.out.stat().st_size,flush=True)
