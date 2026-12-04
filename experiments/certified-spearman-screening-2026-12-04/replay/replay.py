import ctypes as C, io, json, math, statistics, time, zipfile, os, random
import numpy as np, pandas as pd
from scipy.stats import spearmanr
from threadpoolctl import threadpool_limits, threadpool_info

def load():
    fields=['PM2.5','PM10','SO2','NO2','CO','O3']
    cols=[]
    with zipfile.ZipFile('uci.zip') as z:
        for f in sorted(x for x in z.namelist() if x.endswith('.csv')):
            d=pd.read_csv(io.BytesIO(z.read(f))).set_index(['year','month','day','hour'])
            assert len(d)==35064 and d.index.is_unique
            cols.append(d[fields].add_prefix(d.station.iloc[0]+'-'))
    a=pd.concat(cols,axis=1,join='outer').sort_index()
    assert a.shape==(35064,72)
    return np.ascontiguousarray(a.to_numpy().T)

def prep(x, need_ranks=True):
    p,n=x.shape
    good=np.ascontiguousarray(np.isfinite(x),dtype=np.uint8)
    ord=np.ascontiguousarray(np.argsort(x,axis=1,kind='stable'),dtype=np.int32)
    run=np.zeros((p,n),dtype=np.int32)
    rk=np.zeros((p,n),dtype=np.int32) if need_ranks else None
    for k in range(p):
        nobs=good[k].sum(dtype=int)
        o=ord[k,:nobs]; v=x[k,o]
        idx=np.r_[0,np.where(v[1:]!=v[:-1])[0]+1,nobs]
        step=np.diff(idx)
        run[k,idx[:-1]]=step
        if need_ranks:
            rk[k,o]=np.repeat(idx[1:]+idx[:-1]-nobs,step)
    return ord,run,good,rk

def rootup(a):
    return 0 if a==0 else math.isqrt(a-1)+1

def select(a, b, d, da, db):
    # Exact integer certificate for tau=4/5: all roots rounded outwards.
    ra,rb=math.isqrt(a),math.isqrt(b)
    ea,eb=rootup(2*da),rootup(2*db)
    if ra==0 or rb==0 or da>=a or db>=b:
        return False
    return 5*(abs(d)+ea*rb+eb*ra)<4*ra*rb

def screen(good,rk,pairs,method):
    p,n=rk.shape
    assert n*(n-1)**2<2**53
    R=rk.astype(np.float64); sq=R*R
    M=good.astype(np.float64)
    gram=(R@R.T).astype(np.int64); tot=np.sum(sq,axis=1,dtype=np.int64)
    if method=='tight':
        q=(M@M.T).astype(np.int64)
        dels=(sq@(1.-M).T).astype(np.int64)
        D=dels+q*(q.diagonal()[:,None]-q)**2
    elif method=='projected':
        q=(M@M.T).astype(np.int64)
        sums=(R@M.T).astype(np.int64)
        ss=(sq@M.T).astype(np.int64)
        # Bound on any subtraction intermediates, not just final sums.
        assert 2*n**4 < 2**63
        gram=q*gram-sums*sums.T
        D=(q*(q.diagonal()[:,None]-q))**2
        tot2=q*ss-sums*sums
        keep=np.ones(len(pairs),dtype=bool)
        for k,(i,j) in enumerate(pairs.tolist()):
            keep[k]=not select(int(tot2[i,j]),int(tot2[j,i]),int(gram[i,j]),int(D[i,j]),int(D[j,i]))
        return keep
    elif method=='cheap':
        N=good.sum(axis=1,dtype=np.int64)
        d=n-N
        md=sq.max(axis=1).astype(np.int64)
        D=md[:,None]*d[None,:]+N[:,None]*(d[None,:]**2)
    else:
        raise AssertionError(method)
    keep=np.ones(len(pairs),dtype=bool)
    for k,(i,j) in enumerate(pairs.tolist()):
        keep[k]=not select(int(tot[i]), int(tot[j]), int(gram[i,j]), int(D[i,j]),int(D[j,i]))
    return keep

def exact(o,r,g,pairs):
    out=np.zeros((len(pairs),3),dtype=np.int64)
    n=o.shape[1];p=o.shape[0]
    if len(pairs):
        lib.exact(n,p,r.ctypes.data,o.ctypes.data,g.ctypes.data,pairs.ctypes.data,len(pairs),out.ctypes.data)
    return out

def edges(pairs,out):
    return {tuple(ij): (a,b,c) for ij,(a,b,c) in zip(pairs.tolist(),out.tolist())
            if b>0 and c>0 and 25*a*a>=16*b*c}

def once(x,mode,ps):
    t=time.perf_counter()
    o,r,g,rk=prep(x,mode!='exact')
    t1=time.perf_counter()
    if mode=='exact':
        pp=ps
    else:
        pp=ps[screen(g,rk,ps,mode)]
    t2=time.perf_counter()
    rr=exact(o,r,g,pp)
    vals=edges(pp,rr)
    t3=time.perf_counter()
    return vals,rr, (len(pp), (t1-t)*1000,(t2-t1)*1000,(t3-t2)*1000,(t3-t)*1000)

lib=C.CDLL(os.path.abspath('exact.so'))
lib.exact.argtypes=[C.c_int,C.c_int,C.c_void_p,C.c_void_p,C.c_void_p,C.c_void_p,C.c_int,C.c_void_p]
lib.exact.restype=None
if __name__=='__main__':
    x=load();ps=np.ascontiguousarray(np.array(np.triu_indices(x.shape[0],1)).T,dtype=np.int32)
    with threadpool_limits(1):
        ref,rr,_=once(x,'exact',ps)
        watch=random.Random(42).sample(range(len(ps)),64)
        for k in watch:
            i,j=ps[k]; both=np.isfinite(x[i])&np.isfinite(x[j])
            a,b,c=map(int,rr[k])
            assert abs(a/math.sqrt(b*c)-spearmanr(x[i,both],x[j,both]).statistic)<2e-14
        modes=['exact','cheap','tight','projected']
        records={mode:[] for mode in modes}
        for it in range(7):
            for i in range(len(modes)):
                mode=modes[(i+it)%len(modes)]
                e,_,tm=once(x,mode,ps)
                assert e==ref, (mode,set(ref)^set(e))
                records[mode].append(tm)
        print(json.dumps(dict(data=x.shape,pairs=len(ps),edges=len(ref),engine=threadpool_info(),
            measurements=records,medians={k:[statistics.median(xs) for xs in zip(*v)] for k,v in records.items()})))
