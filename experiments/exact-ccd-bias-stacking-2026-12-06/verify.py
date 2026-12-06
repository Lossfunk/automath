import sys, warnings
from contextlib import ExitStack
import numpy as np
from astropy.io import fits
from astropy.wcs import FITSFixedWarning
from bench import readlist,stack,to_tile
warnings.filterwarnings('ignore',category=FITSFixedWarning)

def get_values(files,coords):
    result=[]
    with ExitStack() as ctx:
        opened=[ctx.enter_context(fits.open(f,memmap=False)) for f in files]
        for y,x in coords:
            ys=[int(f[0].section[int(y):int(y)+1,int(x):int(x)+1][0,0]) for f in opened]
            result.append(ys)
    return result

def oracle(ys,k):
    n=len(ys);s=sum(ys);q=sum(x*x for x in ys)
    d=[(n*x-s)**2-k*k*(n*q-s*s) for x in ys]
    kept=[x for x,diff in zip(ys,d) if not k or diff<=0]
    m=len(kept); s=sum(kept); q=sum(x*x for x in kept)
    return s/m,(m*q-s*s)**.5/(m*m**.5),any(dj==0 for dj in d),kept

def check(files):
    rng=np.random.default_rng(901)
    for k in (0,2):
        e=stack(files,'exact',128,k,50000000)
        h,w=e[0].shape
        rr=np.c_[rng.integers(0,h,size=32),rng.integers(0,w,size=32)]
        vals=get_values(files,rr)
        for (y,x),v in zip(rr,vals):
            r=oracle(v,k)
            np.testing.assert_allclose([e[0][y,x],e[1][y,x]],r[:2],atol=1e-13,rtol=1e-15)
        print('sigma',k,'spot_oracle',len(rr),flush=True)
        for m in ('stock','bands','cpp_welford'):
            cmp=stack(files,m,128,k,50000000)
            np.testing.assert_array_equal(cmp[2],e[2])
            err=np.abs(cmp[0]-e[0])
            err2=np.abs(cmp[1]-e[1])
            full=((err>5e-10)|(err2>5e-10))
            count=int(full.sum())
            rr=np.argwhere(full)
            if len(rr):
                r=rr if len(rr)<2500 else rr[rng.choice(len(rr),2500,replace=False)]
                vals=get_values(files,r)
                borders=0
                for (y,x),v in zip(r,vals):
                    o=oracle(v,k)
                    borders+=o[2]
                    np.testing.assert_allclose([e[0][y,x],e[1][y,x]],o[:2],atol=1e-13,rtol=1e-15)
                print('difference pixels checked',len(r),'exact threshold',borders,flush=True)
                assert k>0 and borders==len(r)
            else: assert count==0
            print(m,'sigma',k,'data max err',err.max(),'unc max err',err2.max(),'num diffs > 5e-10',count,
                  'mask all matched',flush=True)
            del cmp,err,err2,full,rr
        del e

if __name__=='__main__':
    check(readlist(sys.argv[1],'BIAS'))
