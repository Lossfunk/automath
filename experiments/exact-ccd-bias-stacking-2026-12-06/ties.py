"""Diagnostic for binary64 ambiguity at exact boundaries, not a prevalence estimate."""
import numpy as np
from astropy.nddata import CCDData
from ccdproc import Combiner

def clipping(a,k):
    c=Combiner([CCDData(v,unit="adu") for v in a])
    c.sigma_clipping(low_thresh=k,high_thresh=k,func="mean",dev_func="std")
    return c

for k in (2,3):
    n=k*k+1
    cases=[]
    for limit in (4,16,256,1024,8192,32768):
     for b in range(limit,limit+30):
      for d in range(1,60):
       if 0<=b-d<limit:
        cases.append((b-d,*([b]*(n-1))))
    c=clipping(np.array(cases,dtype=np.uint16).T[:,None,:],k)
    # These values satisfy the exact non-strict squared-distance inequality.
    number=np.count_nonzero(c.data_arr.mask[0])
    print(f'{len(cases)} known exact {k}-sigma ties; ccdproc rejected the low value {number} times')
    if number:
        ix=np.flatnonzero(c.data_arr.mask[0,0])[0]
        a=cases[ix]
        print('example',a,'exact mean',sum(a)/n,'stock clipped mean',c.average_combine().data[0,ix])
for bias in (0,2):
    a=np.array([2,5,5,5,5],dtype=np.uint16)+bias
    c=clipping(a[:,None,None],2)
    print('uniform offset',bias,'exact mean',np.mean(a),'stock clipped mean',c.average_combine().data[0,0],
          'masked exposures',int(c.data_arr.mask.sum()))
