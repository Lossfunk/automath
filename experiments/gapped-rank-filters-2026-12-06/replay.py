from pathlib import Path
import ctypes as c, hashlib, json, time
import numpy as np
from scipy.ndimage import rank_filter
import scipy

d=Path(__file__).resolve().parent
lib=c.CDLL(str(d/'rank.so'))
vec=lambda dt: np.ctypeslib.ndpointer(dtype=dt,ndim=1,flags='C_CONTIGUOUS')
lib.filter_rank.argtypes=[vec(np.uint16),vec(np.uint16),c.c_int,vec(np.int32),c.c_int,vec(np.int32),c.c_int,vec(np.int32),c.c_int,c.c_int,c.c_int,c.c_int]
lib.filter_rank.restype=c.c_int
libcpp=c.CDLL(str(d/'native.so'))
for native in (libcpp.tree_rank,libcpp.direct_rank):
    native.argtypes=lib.filter_rank.argtypes
    native.restype=c.c_int

modes={'nearest':'edge','reflect':'symmetric','mirror':'reflect','wrap':'wrap','constant':'constant'}
def padded(x,f,mode,origin,cval):
    l=len(f)//2+origin
    return np.pad(x,(l,len(f)-1-l),mode=modes[mode],**({'constant_values':cval} if mode=='constant' else {}))

def fast(x,f,k,mode='nearest',origin=0,cval=0,impl=lib.filter_rank):
    if len(x)==0 or len(f)>65535 or not (0<=k<np.count_nonzero(f)):
        raise ValueError('unsupported size or rank')
    if x.dtype!=np.uint16 or len(x)>100_000_000 or not -(len(f)//2) <= origin < (len(f)+1)//2 or not 0 <= cval <= 65535:
        raise ValueError('unsupported dtype, origin or input length')
    p=padded(x,f,mode,origin,cval)
    o=np.flatnonzero(f).astype(np.int32)
    n=len(x)
    def plan(s):
        a=np.setdiff1d(o,o+s,assume_unique=True)
        b=np.setdiff1d(o,o-s,assume_unique=True)
        return (min(n,s)*len(o)+max(0,n-s)*(len(a)+len(b)),s,a,b)
    _,s,drop,enter=min((plan(i) for i in (1,2,3,4,8) if i<=n),key=lambda a:a[0])
    out=np.empty_like(x,order='C')
    levels=1<<int(p.max()).bit_length()
    status=impl(p,out,n,o,len(o),drop,len(drop),enter,len(enter),s,k,levels)
    if status: raise MemoryError()
    return out

def fallback(x,f,k,mode='nearest',origin=0,cval=0):
    return rank_filter(x[None,:],k,footprint=f[None,:],mode=mode,origin=(0,origin),cval=cval)[0]

def part(x,f,k,mode='nearest',origin=0,cval=0):
    p=padded(x,f,mode,origin,cval)
    a=np.lib.stride_tricks.sliding_window_view(p,len(f))
    out=np.empty_like(x)
    step=max(1,262144//int(f.sum()))
    for i in range(0,len(x),step):
        z=a[i:i+step,f].copy(order='C')
        z.partition(k,axis=1)
        out[i:i+step]=z[:,k]
    return out

def residues(x,f,k):
    # Strong baseline for regular alternating footprint, with exact original padding.
    o=np.flatnonzero(f); (s,)=np.unique(np.diff(o)); m=len(o)
    p=padded(x,f,'nearest',0,0)
    out=np.empty_like(x)
    for r in range(min(s,len(x))):
        count=len(out[r::s]); a=p[r+o[0]:r+o[0]+s*(count+m-1):s]
        q=rank_filter(a,k,size=m,mode='nearest')
        out[r::s]=q[m//2:m//2+count]
    return out

def tests():
    g=np.random.default_rng(8163)
    for _ in range(450):
        x=g.integers(0,65536,size=g.integers(1,85),dtype=np.uint16)
        f=g.random(g.integers(1,61))<g.random()
        if not f.any():f[g.integers(len(f))]=True
        k=g.integers(f.sum()); origin=g.integers(-(len(f)//2),(len(f)+1)//2)
        mode=g.choice(list(modes)); cval=47119
        actual=fast(x,f,k,mode,origin,cval)
        np.testing.assert_array_equal(actual,part(x,f,k,mode,origin,cval))
        np.testing.assert_array_equal(actual,fallback(x,f,k,mode,origin,cval))
    x=np.arange(10,dtype=np.uint16); f=np.array([1,0,1,0,1],dtype=bool)
    print('known released 1D witness',rank_filter(x,1,footprint=f,mode='nearest').tolist(),fast(x,f,1).tolist(),flush=True)

def bench():
    source=d/'ecg.dat'
    print('versions',scipy.__version__,np.__version__,'input sha256',hashlib.sha256(source.read_bytes()).hexdigest(),flush=True)
    x=np.load(source)['ecg'].astype(np.uint16)
    g=np.random.default_rng(123)
    fixed=[('two_runs_722',np.r_[np.ones(361),np.zeros(73),np.ones(361)]),('two_runs_32',np.r_[np.ones(16),np.zeros(7),np.ones(16)]),('alternating_401',np.arange(801)%2==0),('dense_401',np.ones(401)),('irregular_101',g.random(201)<.5)]
    for name,mask in fixed:
        f=mask.astype(bool); k=int(f.sum()//2)
        ref=part(x,f,k); fs=[('fallback2d',fallback),('partition',part),('rolling',fast),('native_tree',lambda *a: fast(*a,impl=libcpp.tree_rank)),('native_nth',lambda *a: fast(*a,impl=libcpp.direct_rank))]
        if name.startswith('alternating'): fs.append(('residue_scipy',residues))
        if name.startswith('dense'): fs.append(('dense_scipy',lambda x,f,k: rank_filter(x,k,size=len(f),mode='nearest')))
        row={}
        for alg,fn in fs:
            np.testing.assert_array_equal(fn(x,f,k),ref)
            ts=[]
            for _ in range(5):
                start=time.perf_counter(); ans=fn(x,f,k); ts.append((time.perf_counter()-start)*1000)
                np.testing.assert_array_equal(ans,ref)
            row[alg]=round(float(np.median(ts)),3)
        print(json.dumps(dict(test=name,x=len(x),support=int(f.sum()),milliseconds=row)),flush=True)

if __name__=='__main__':
    tests();bench()
