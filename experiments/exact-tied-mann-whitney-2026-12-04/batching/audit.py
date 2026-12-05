"""Exact calibration audit of SciPy Mann-Whitney method choices."""
import itertools
import json
from random import Random
from fractions import Fraction
import numpy as np
import scipy
from scipy.stats import mannwhitneyu as mwu, PermutationMethod
from exact import test

def show(x, y):
    e = test(list(x),list(y))
    opts = dict(alternative='two-sided')
    print(x,y, 'exact_ref',str(e),'untied',mwu(x,y,method='exact',**opts).pvalue,
          'normal',mwu(x,y,method='asymptotic',**opts).pvalue,
          'permutation',mwu(x,y,method=PermutationMethod(n_resamples=np.inf),**opts).pvalue)
    assert abs(float(e)-mwu(x,y,method=PermutationMethod(n_resamples=np.inf),**opts).pvalue)<1e-14

def reporter():
    x=np.array([0,1,2,3,9]); y=np.array([4,5,6,7,8,10,11])
    b=x+20
    untied=mwu([x,b],[y,y+20],axis=-1,method='auto').pvalue[0]
    b[1]=b[0]
    mixed=mwu([x,b],[y,y+20],axis=-1,method='auto').pvalue[0]
    single=mwu(x,y,method='auto').pvalue
    ref=test(list(x),list(y))
    assert single==untied and abs(single-float(ref))<1e-14 and single<.05<mixed
    print('reporter single/untied batch/mixed batch',single,untied,mixed,'exact',str(ref))
    show([0,0,1,1,1],[1,1,1,2,2,2])
    show([1,1,2,2,2],[0,0,1,1,1,1])

def pool_audit():
    n,k=11,5
    ix=np.array(list(itertools.combinations(range(n),k)))
    mask=np.zeros((len(ix),n),dtype=bool)
    np.put_along_axis(mask,ix,True,axis=1)
    iy=np.nonzero(~mask)[1].reshape(len(ix),n-k)
    masks=np.array(list(itertools.product([0,1],repeat=n-1))[1:-1])
    pools=np.column_stack([np.zeros(len(masks),dtype=int),np.cumsum(masks,axis=1)])
    print('ordered tie profiles',len(pools),'allocations/profile',len(ix))
    over=np.zeros(3,dtype=int); extra=np.zeros(3,dtype=int); missed=extra.copy()
    thresholds=[Fraction(1,100),Fraction(1,40),Fraction(1,20)]
    for row,pool in enumerate(pools):
        xs,ys=pool[ix],pool[iy]
        u2=(2*(xs[:,:,None]>ys[:,None,:])+(xs[:,:,None]==ys[:,None,:])).sum(axis=(1,2))
        native=mwu(xs,ys,axis=-1,method='asymptotic')
        np.testing.assert_array_equal(2*native.statistic,u2)
        u,inv,counts=np.unique(u2,return_inverse=True,return_counts=True)
        raw=np.minimum(len(ix),2*np.minimum(np.cumsum(counts),np.cumsum(counts[::-1])[::-1]))[inv]
        for j,t in enumerate(thresholds):
            exact=raw*t.denominator<=len(ix)*t.numerator
            normal=native.pvalue<=float(t)
            assert exact.sum()*t.denominator<=len(ix)*t.numerator
            over[j]+=normal.sum()*t.denominator>len(ix)*t.numerator
            extra[j]+=(normal&~exact).sum()
            missed[j]+=(exact&~normal).sum()
            if j==2 and list(np.bincount(pool))==[2,6,3]:
                print('2,6,3 conditional normal/exact rejections:',normal.sum(),exact.sum(),'of',len(ix))
    print('thresholds',[str(t) for t in thresholds],'over nominal profiles',over.tolist(),
          'extra',extra.tolist(),'missed',missed.tolist())

def wine():
    r=Random(20261205)
    red=json.load(open('../red.json')); white=json.load(open('../white.json'))
    ts=[Fraction(1,100),Fraction(1,40),Fraction(1,20)]
    for k in (5,8,16,32):
        xs=[r.sample(red,k) for _ in range(300)]; ys=[r.sample(white,k) for _ in range(300)]
        approx=mwu(xs,ys,axis=-1,method='auto').pvalue
        normal=mwu(xs,ys,axis=-1,method='asymptotic').pvalue
        np.testing.assert_array_equal(approx,normal)
        ref=[test(x,y) for x,y in zip(xs,ys)]
        a=[np.array([p<=t for p in ref]) for t in ts]
        b=[approx<=float(t) for t in ts]
        print('wine',k,len(ref),'exact rejects',[int(x.sum()) for x in a],
              'auto extra',[int((y&~x).sum()) for x,y in zip(a,b)],
              'auto missed',[int((x&~y).sum()) for x,y in zip(a,b)])
        if k == 8:
            i = next(i for i in range(len(ref)) if b[2][i] & ~a[2][i])
            print("wine example:", xs[i], ys[i], "auto", approx[i], "conditional exact", str(ref[i]))
            show(xs[i],ys[i])
        for j in range(3 if k<=8 else 0):
            p=mwu(xs[j],ys[j],method=PermutationMethod(n_resamples=np.inf,batch=256)).pvalue
            assert abs(p-float(ref[j]))<1e-14

if __name__=='__main__':
    print('SciPy',scipy.__version__,'NumPy',np.__version__)
    reporter(); pool_audit(); wine()
