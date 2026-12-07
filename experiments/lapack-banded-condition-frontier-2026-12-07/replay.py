import ctypes as c, hashlib, json, math, os, time
from pathlib import Path
from itertools import product
import numpy as np
import scipy
from scipy.linalg import cholesky_banded, cho_solve_banded
import scipy.linalg._fblas

d=Path(__file__).resolve().parent
local=c.CDLL(str(d/os.environ.get('PAIR_OUTPUT','paired.so')))
openblas=next(Path(scipy.__file__).parent.parent.joinpath('scipy.libs').glob('libscipy_openblas-*.so'))
stock=c.CDLL(str(openblas))
asint=lambda x:c.byref(c.c_int(int(x)))
asdouble=lambda x:c.byref(c.c_double(float(x)))
ptr=lambda x:c.c_void_p(x.ctypes.data)
length=lambda: c.c_size_t(1)
abi={'ref':(local,'','ref_'),'far':(local,'','far_'),'wheel':(stock,'scipy_','_')}
def fn(which,name):
    lib,prefix,suffix=abi[which]
    f=getattr(lib,prefix+name+suffix)
    f.restype=None
    return f
def latbs(which,ab,b,u,t,diag,cnorm=None):
    f=fn(which,'dlatbs')
    x=b.copy()
    cn=np.empty_like(x) if cnorm is None else cnorm.copy()
    ns=b'N' if cnorm is None else b'Y'
    result=c.c_double(-1); info=c.c_int(-999)
    f(u,t,diag,ns,asint(x.size),asint(ab.shape[0]-1),ptr(ab),
      asint(ab.shape[0]),ptr(x),c.byref(result),ptr(cn),c.byref(info),
      length(),length(),length(),length())
    return (x,result.value,cn,info.value)

def aligned(n,dtype):
    dt=np.dtype(dtype); store=np.empty(n+64//dt.itemsize,dtype=dt)
    start=((-store.ctypes.data)%64)//dt.itemsize
    return store[start:start+n]

def cond(which,ab,u='U',a_norm=None,norm='1'):
    n=ab.shape[1]; kd=ab.shape[0]-1
    work=aligned(3*n,np.float64)
    iw=aligned(n,np.int32)
    result=c.c_double(-1); info=c.c_int(-999)
    common=[asint(n),asint(kd),ptr(ab),asint(kd+1)]
    end=[c.byref(result),ptr(work),ptr(iw),c.byref(info)]
    if a_norm is None:
        fn(which,'dtbcon')(norm.encode(),u.encode(),b'N',*common,*end,length(),length(),length())
    else:
        fn(which,'dpbcon')(u.encode(),*common,asdouble(a_norm),*end,length())
    assert info.value==0,info.value
    return result.value

def check(a,b):
    assert a[1].hex()==b[1].hex() and a[3]==b[3],(a,b)
    for i in (0,2):
        np.testing.assert_array_equal(a[i].view(np.uint64),b[i].view(np.uint64))

def randomized():
    g=np.random.default_rng(8)
    count=0; smallscale=0; zeros=0
    for n,kd in [(1,0),(12,1),(32,0),(32,4),(63,7),(79,9),(96,13),(250,5),(1024,3)]:
        for u,t,diag,scale,seed in product(b'UL',b'NT',b'NU',range(5),range(4)):
            u,t,diag=bytes([u]),bytes([t]),bytes([diag])
            # Runs include fast path, path where heuristic is conservative,
            # power-of-two extreme values, and finite singular matrices.
            if scale==0:
                ab=np.asfortranarray(g.uniform(-.4,.4,size=(kd+1,n)))
                ab[-1 if u==b'U' else 0]=g.uniform(1,3,size=n)
                b=g.normal(size=n)
            elif scale==1:
                ab=np.asfortranarray(g.uniform(-2,2,size=(kd+1,n)))
                ab[-1 if u==b'U' else 0]=g.uniform(.1,.7,size=n)
                b=g.normal(size=n)
            elif scale in (2,3):
                z=25 if scale==2 else 330
                ab=np.asfortranarray(np.ldexp(g.uniform(-1,1,size=(kd+1,n)),g.integers(-z,z+1,size=(kd+1,n))))
                b=np.ldexp(g.uniform(-1,1,size=n),g.integers(-500,500,size=n))
            else:
                ab=np.asfortranarray(g.uniform(-.4,.4,size=(kd+1,n)))
                ab[-1 if u==b'U' else 0]=g.uniform(.1,2,size=n)
                ab[-1 if u==b'U' else 0, n//2]=0.
                b=g.normal(size=n)
            a=latbs('ref',ab,b,u,t,diag)
            p=latbs('far',ab,b,u,t,diag)
            check(a,p);count+=1
            check(latbs('ref',ab,b,u,t,diag,a[2]),latbs('far',ab,b,u,t,diag,a[2]));count+=1
            smallscale+=0<a[1]<1;zeros+=a[1]==0
    print('DLATBS bitwise upper/lower, trans/nontrans, unit/nonunit, both normin:',count,'first-pass rescaled:',smallscale,'first-pass scale 0:',zeros,flush=True)
    n_cases=0
    for n in [32,61,128,253,500]:
        for k,u,sh in product([0,1,2,4],'UL',[1e-40,.1,10,1e60]):
            f=np.asfortranarray(g.uniform(-.08,.08,(k+1,n))*sh)
            f[(-1 if u=='U' else 0)]=g.uniform(.2,2,n)*sh
            for norm in ('1','I'):
                ref,far,wheel=(cond(x,f,u,norm=norm) for x in abi)
                assert ref.hex()==far.hex()==wheel.hex()
                n_cases+=1
    print('DTBCON bitwise across paired build and packaged wheel:',n_cases,flush=True)

def weights(n,lam,obs=None,positive=False):
    w=np.ones(n) if obs is None else obs
    f=np.zeros((3,n),order='F')
    f[0,2:]=lam
    f[1,1:]=-4*lam
    f[1,1]=f[1,-1]=-2*lam
    f[2,:]=w+6*lam
    f[2,1]=w[1]+5*lam; f[2,-2]=w[-2]+5*lam
    f[2,0]=w[0]+lam; f[2,-1]=w[-1]+lam
    if positive:f[1]*=-1 # exact diagonal-sign congruence
    col=f[2].copy()
    col[1:]+=np.abs(f[1,1:]);col[:-1]+=np.abs(f[1,1:])
    col[2:]+=np.abs(f[0,2:]);col[:-2]+=np.abs(f[0,2:])
    return f,col.max()

def measure(f,nreps):
    vals=[];outs=[]
    for _ in range(nreps):
        t=time.perf_counter(); y=f();vals.append(1e3*(time.perf_counter()-t));outs.append(y)
    return round(float(np.median(vals)),3),outs[-1]

def benchmark():
    x=(np.load(d/'ecg.dat')['ecg'].astype(float)-1024.)/200.
    print('input-sha256',hashlib.sha256((d/'ecg.dat').read_bytes()).hexdigest(),scipy.__version__,np.__version__,openblas.name,flush=True)
    for n,lam,label in [(4000,36.,'whittaker'),(16000,36.,'whittaker'),(len(x),36.,'whittaker'),(len(x),2e-4,'fast_control'),(len(x),4500.,'high_lambda')]:
        ab,anorm=weights(n,lam)
        start=time.perf_counter()
        fac=cholesky_banded(ab,check_finite=True)
        fact_t=(time.perf_counter()-start)*1000
        solve_t,b=measure(lambda:cho_solve_banded((fac,False),x[:n]),5)
        def no_condition():
            a,an=weights(n,lam)
            ff=cholesky_banded(a,check_finite=True)
            return cho_solve_banded((ff,False),x[:n])
        nocheck,_=measure(no_condition,5)
        def pipeline(which):
            a,an=weights(n,lam)
            ff=cholesky_banded(a,check_finite=True)
            return cond(which,ff,a_norm=an),cho_solve_banded((ff,False),x[:n])
        # Three full-pipeline repeats including selected stock controls.
        rep=3
        run={}; est={}; outputs={}
        for q in ('far','wheel','ref'):
            run[q], (est[q],outputs[q])=measure(lambda:pipeline(q),rep)
        ulps=max(abs(v-est['ref'])/math.ulp(est['ref']) for v in est.values())
        assert ulps<=8,est
        for y in outputs.values():np.testing.assert_array_equal(b.view(np.uint64),y.view(np.uint64))
        print(json.dumps(dict(label=label,n=n,lam=lam,rcond=est['far'],fact_ms=fact_t, solve_ms=solve_t,no_condition_ms=nocheck,pipeline_ms=run,max_estimate_ulp=ulps,repetitions=rep)),flush=True)
    # An independent application-standard negative control: tridiagonal
    # heat smoothing with exact comparison-matrix LAPACK DPTCON.
    n=len(x)
    ab=np.zeros((2,n),order='F'); ab[0,1:]=-1.; ab[1,:]=3.0
    fac=cholesky_banded(ab)
    e=np.full(n-1,-1.); diag=np.full(n,3.0); info=c.c_int()
    def pt():
        dd=diag.copy();ee=e.copy();w=np.empty(n);r=c.c_double()
        getattr(stock,'scipy_dpttrf_')(asint(n),ptr(dd),ptr(ee),c.byref(info))
        assert info.value==0
        getattr(stock,'scipy_dptcon_')(asint(n),ptr(dd),ptr(ee),asdouble(5),c.byref(r),ptr(w),c.byref(info))
        assert info.value==0
        return r.value
    print('tridiagonal control (DPTCON includes factor; DPBCON reuses factor):',
          measure(pt,5),measure(lambda:cond('far',fac,a_norm=5),5),flush=True)

def rounding_modes():
    # Linux glibc/x86-64 fenv constants. Nondefault modes must take the old path.
    libm=c.CDLL('libm.so.6')
    prev=libm.fegetround()
    try:
        for mode in [0x400,0x800,0xc00]:
            assert libm.fesetround(mode)==0
            n=256; b=np.linspace(-1.,1.,n); ab=np.zeros((4,n),order='F')
            for u in (b'U',b'L'):
                ab.fill(0.2)
                ab[-1 if u==b'U' else 0,:]=0.04
                check(latbs('ref',ab,b,u,b'N',b'N'),latbs('far',ab,b,u,b'N',b'N'))
    finally:
        assert libm.fesetround(prev)==0
    print('Nondefault-rounding bypass: 6 matched',flush=True)

if __name__=='__main__':
    randomized()
    rounding_modes()
    benchmark()
