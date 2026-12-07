from pathlib import Path
import ctypes
import numpy as np
from scipy import sparse
import pandas as pd
lib=ctypes.CDLL(str(Path(__file__).resolve().parent/"complement.so"))
DOUBLE=np.ctypeslib.ndpointer(dtype=np.float64,flags="C_CONTIGUOUS")
BOOL=np.ctypeslib.ndpointer(dtype=np.bool_,flags="C_CONTIGUOUS")
UINT=np.ctypeslib.ndpointer(dtype=np.uint32,flags="C_CONTIGUOUS")
lib.sparse_correction.argtypes=[ctypes.c_size_t,ctypes.c_size_t,DOUBLE,BOOL,DOUBLE,DOUBLE,UINT]
lib.sparse_correction.restype=None
lib.run_correction.argtypes=lib.sparse_correction.argtypes
lib.run_correction.restype=ctypes.c_int
lib.prepare_fast.argtypes=[ctypes.c_size_t,ctypes.c_size_t,DOUBLE,DOUBLE,BOOL,UINT,DOUBLE,DOUBLE]
lib.prepare_fast.restype=ctypes.c_int

def prepare(a):
    a=np.ascontiguousarray(a,dtype=np.float64)
    good=np.isfinite(a)
    nobs=good.sum(axis=0)
    # Exact centering for locally nearby values. Scaling guards exponent range
    # in the squares; extreme opposite signs get divided before differencing.
    origin=np.where(nobs>0,a[np.argmax(good,axis=0),np.arange(a.shape[1])],0.0)
    z=np.zeros_like(a)
    with np.errstate(over="ignore"):
        np.subtract(a,origin,out=z,where=good)
    s=np.max(np.abs(z),axis=0)
    for j in np.flatnonzero(~np.isfinite(s)):
        v=a[good[:,j],j]; mag=np.max(np.abs(v))
        z[good[:,j],j]=v/mag-origin[j]/mag
        s[j]=np.max(np.abs(z[:,j]))
    s[s==0]=1
    z/=s
    # Removing the global mean improves the conditioning of later correction;
    # omitted elements remain zero and cannot contribute to Gram products.
    m=z.sum(axis=0)/np.maximum(nobs,1)
    np.subtract(z,m,out=z,where=good)
    s=np.max(np.abs(z),axis=0)
    s[s==0]=1
    z/=s
    return z,good,nobs

def exact_two_pass(a,b):
    if len(a)==2:
        dx=int(a[1]>a[0])-int(a[1]<a[0])
        dy=int(b[1]>b[0])-int(b[1]<b[0])
        return float(dx*dy) if dx and dy else np.nan
    def norm(x):
        with np.errstate(over="ignore"):
            z=x-x[0]
        if not np.all(np.isfinite(z)):
            q=np.max(np.abs(x));x=x/q;z=x-x[0]
        q=np.max(np.abs(z))
        if q==0:return None
        z=z/q; z-=z.mean()
        return z/np.linalg.norm(z)
    u,v=norm(a),norm(b)
    return np.nan if u is None or v is None else np.clip(u@v,-1.,1.)

def prepared_fast(a):
    a=np.ascontiguousarray(a,dtype=np.float64)
    n,p=a.shape
    if n<2**32:
        z=np.empty_like(a);g=np.empty_like(a,dtype=bool)
        nobs=np.empty(p,dtype=np.uint32)
        s=np.zeros(p);q=np.zeros(p)
        if lib.prepare_fast(n,p,a,z,g,nobs,s,q):return z,g,nobs.astype(np.int64),s,q
    z,g,nobs=prepare(a)
    return z,g,nobs,z.sum(axis=0),np.einsum("ij,ij->j",z,z)

def calc(a,mode="fused",min_periods=1,guard=True,report=False,fastprep=False):
    if mode=="stock":return pd.DataFrame(a).corr(min_periods=min_periods).to_numpy()
    if a.shape[0]<2 or a.shape[1]==0:return pd.DataFrame(a).corr(min_periods=min_periods).to_numpy()
    if a.shape[0]>=2**32 and mode in ("fused","runs"):mode="dense"
    if fastprep:
        z,good,nobs,glob1,glob2=prepared_fast(a)
    else:
        z,good,nobs=prepare(a)
        glob1=z.sum(axis=0)
        glob2=np.einsum("ij,ij->j",z,z)
    n,p=z.shape
    gram=z.T@z
    if mode in ("fused","runs"):
        jN=np.zeros((p,p),dtype=np.uint32)
        j1=np.zeros((p,p))
        j2=np.zeros((p,p))
        if mode=="fused" or not lib.run_correction(n,p,z,good,j1,j2,jN):
            lib.sparse_correction(n,p,z,good,j1,j2,jN)
        counts=nobs[None,:]-jN
        one=glob1[None,:]-j1
        two=glob2[None,:]-j2
    elif mode=="sparse":
        k=sparse.csr_matrix(np.logical_not(good.T),dtype=np.float64)
        counts=nobs[None,:]-np.asarray(k.sum(axis=1))+(k@k.T).toarray()
        one=glob1[None,:]-k@z
        two=glob2[None,:]-k@(z*z)
    elif mode=="dense":
        v=good.astype(np.float64)
        counts=v.T@v
        one=v.T@z
        two=v.T@(z*z)
    elif mode=="dense-packed":
        v=good.astype(np.float64)
        out=v.T@np.concatenate([v,z,z*z],axis=1)
        counts,one,two=np.split(out,3,axis=1)
    else:
        raise ValueError(mode)
    enough=counts>=max(min_periods,2)
    inv=1.0/np.maximum(counts,1)
    var=two-one*one*inv
    cov=gram-one*one.T*inv
    # Exact-real formula; deliberately use a conservative empirical fallback
    # for large subtraction cancellation / global-vs-pair dynamic range.
    possible=enough&(glob2[None,:]>0)&(glob2[:,None]>0)
    low=var<=1.e-3*glob2[None,:]
    bad=possible&(low|low.T|(counts==2))
    with np.errstate(divide="ignore",invalid="ignore"):
        result=np.clip((cov/np.sqrt(var))/np.sqrt(var.T),-1.,1.)
    result[~possible]=np.nan
    if guard:
        for i,j in zip(*np.nonzero(np.triu(bad))):
            v=good[:,i]&good[:,j]
            result[i,j]=result[j,i]=exact_two_pass(a[v,i],a[v,j])
    if report:return result,int(np.count_nonzero(np.triu(bad)))
    return result


def masked_groups(a,min_periods=1):
    # Genuine centered BLAS on each pair of column mask groups.
    good=np.isfinite(a)
    groups={}
    for j,bits in enumerate(np.packbits(good.T,axis=1)):
        groups.setdefault(bits.tobytes(),[]).append(j)
    groups=list(groups.values())
    p=a.shape[1]
    r=np.full((p,p),np.nan)
    def normalize(rows,cols):
        z=a[np.ix_(rows,cols)]
        z-=z[0]
        z-=z.mean(axis=0)
        q=np.sqrt((z*z).sum(axis=0))
        with np.errstate(invalid="ignore",divide="ignore"):
            return z/q
    for i,L in enumerate(groups):
        for R in groups[i:]:
            rows=np.flatnonzero(good[:,L[0]]&good[:,R[0]])
            if len(rows)<max(2,min_periods):continue
            x=normalize(rows,L);y=x if L is R else normalize(rows,R)
            cov=np.clip(x.T@y,-1,1)
            r[np.ix_(L,R)]=cov;r[np.ix_(R,L)]=cov.T
    return r
