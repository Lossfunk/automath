from pathlib import Path
import ast
import hashlib
import numpy as np
import scipy
from scipy.signal import correlate,correlation_lags
from time import perf_counter_ns
from statistics import median

def pinned_helpers():
    candidates=[(Path('cupy_excerpt.py'), ['correlation_lags','_apply_conv_mode'])]
    if not candidates[0][0].is_file():
        candidates=[(Path('cupy_signaltools.py'),['correlation_lags']),(Path('cupy_signaltools_core.py'),['_apply_conv_mode'])]
    namespace={'cupy':np}
    for file,names in candidates:
        found={n.name:n for n in ast.parse(file.read_text()).body if isinstance(n,ast.FunctionDef)}
        code=compile(ast.Module(body=[found[n] for n in names],type_ignores=[]),str(file),'exec')
        exec(code,namespace)
    return namespace['correlation_lags'], namespace['_apply_conv_mode']

def expected(n,m):
    return np.arange(n,dtype=np.int64)-m//2

def oracle(x,y):
    n,m=len(x),len(y)
    full=np.correlate(x,y,'full')
    a=(m-1)//2
    return full, full[a:a+n]

def check_small():
    rng=np.random.default_rng(313)
    lagfun,crop=pinned_helpers()
    for n in range(1,49):
        for m in range(1,49):
            label=expected(n,m)
            d=n%2==1 and m%2==0
            x=rng.integers(-3,4,n); y=rng.integers(-3,4,m)
            full,ideal=oracle(x,y)
            assert np.array_equal(crop(full,x.shape,y.shape,'same',(0,)),ideal)
            assert np.array_equal(lagfun(n,m,'same')-label,np.full(n,int(d)))
            assert np.array_equal(correlation_lags(n,m,'same')-label,np.full(n,int(d)))
            for k in ('direct','fft','auto'):
                assert np.array_equal(correlate(x,y,'same',method=k),ideal),(n,m,k)
    print('Small integer pairs 2304, all three SciPy score modes and pinned CuPy source helper/crop agree with parity prediction')
    x=np.array([0,1,0]);y=np.array([1,0])
    print('Simple fixture',x.tolist(),y.tolist(),correlate(x,y,'same').tolist(),correlation_lags(3,2,'same').tolist(),expected(3,2).tolist())
    x=np.zeros(3,dtype=int); y=np.zeros(2,dtype=int)
    assert (correlate(x,y,'same',method='direct')==0).all()
    assert expected(3,2)[0]==-1 and correlation_lags(3,2,'same')[0]==0

def speech():
    f=Path('goforward.raw')
    p=f.read_bytes()
    assert hashlib.sha1(f'blob {len(p)}\0'.encode()+p).hexdigest()=='350b76a92902e0580728fe675ee50753a383ffae'
    x=np.frombuffer(p,dtype='<i2').astype(np.int64)
    lagfun,crop=pinned_helpers()
    for n,m in ((1001,1000),(1001,1100),(1000,1000),(1001,1001),(1000,1001)):
        cnt=hits=oldhits=deltas=max_error=0
        lab=expected(n,m); old=correlation_lags(n,m,'same')
        assert np.array_equal(old,lagfun(n,m,'same'))
        for j in range(8000,41001,1500):
            for d in (-9,-5,-1,0,1,5,9):
                a,b=x[j:j+n],x[j+d:j+d+m]
                full,ideal=oracle(a,b)
                assert np.array_equal(crop(full,a.shape,b.shape,'same',(0,)),ideal)
                for k in ('direct','fft','auto'):
                    v=correlate(a,b,'same',method=k)
                    assert np.array_equal(v,ideal),(n,m,j,d,k)
                v=correlate(a.astype(float),b.astype(float),'same',method='fft')
                max_error=max(max_error,abs(v-ideal).max())
                at=int(np.argmax(ideal))
                cnt+=1
                hits+=int(lab[at]==d); oldhits+=int(old[at]==d)
                deltas+=int(lab[at]!=old[at])
        print('speech',n,m,cnt,'correct labels recover',hits,'stock',oldhits,'different',deltas,'max float fft error',max_error)

def memory():
    n,m=4097,1_000_000
    l=correlation_lags(n,m,'same')
    g=np.arange(-(m//2),n-m//2,dtype=np.int64)
    assert np.array_equal(l-1,g)
    print('retained numpy buffer bytes old',l.base.nbytes,'fixed',g.nbytes,'not correlation storage')
    r={'stock':[],'new':[]}
    funcs={'stock':lambda:correlation_lags(n,m,'same'),'new':lambda:np.arange(-(m//2),n-m//2,dtype=np.int64)}
    # Narrow lag-only allocation microbenchmark, no conclusion about convolution time.
    for z in range(100):
        for name in (('stock','new') if z%2==0 else ('new','stock')):
            start=perf_counter_ns();v=funcs[name](); r[name].append((perf_counter_ns()-start)/1000)
            assert v.size==n
    print('lag helper only warm median us', {k: median(v) for k,v in r.items()})

if __name__=='__main__':
    print('SciPy',scipy.__version__,'NumPy',np.__version__)
    check_small();speech();memory()
