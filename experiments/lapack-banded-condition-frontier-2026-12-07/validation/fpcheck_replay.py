"""Hold the merged public SciPy source and all LAPACK kernels fixed; only swap the nonperiodic validation loop."""
import hashlib,inspect,json,os,time,warnings
from pathlib import Path
import numpy as np
from scipy.interpolate import make_lsq_spline, _bsplines as bs

d=Path(__file__).resolve().parent
assert Path(bs.__file__).read_bytes()==(d/'bsplines.current.py').read_bytes()
source=inspect.getsource(bs.fpcheck)
anchor="        for j in range(1, nk3+1):"
assert source.count(anchor)==1
guard="""        if (x.dtype == t.dtype == np.dtype(np.float64)
                and np.all(np.isfinite(x)) and np.all(np.isfinite(t))
                and np.all(x[1:] >= x[:-1])):
            idx = np.searchsorted(x, t[1:nk3 + 1], side="right")
            if np.any(idx >= m - 1) or np.any(x[idx] >= t[k + 2:nk3 + k + 2]):
                raise ValueError(mesg)
            return
"""
ns={}
exec(compile(source.replace(anchor,guard+anchor),'<fpcheck-sorted>','exec'),bs.__dict__,ns)
stock,fast=bs.fpcheck,ns['fpcheck']

def status(fn,x,t,k,periodic=False):
    try: return ('ok',fn(x,t,k,periodic=periodic))
    except ValueError as e: return ('error',str(e))

g=np.random.default_rng(9043)
pass_n=fail_n=0
for j in range(1400):
    # Many valid/failing fixtures in NumPy float64, plus fallbacks with other dtypes.
    n=int(g.integers(12,90)); k=int(g.integers(1,6))
    x=np.sort(g.integers(0,1000,size=n)).astype(float);t=np.r_[[x[0]]*(k+1), np.linspace(x[0],x[-1],int(g.integers(4,18)))[1:-1], [x[-1]]*(k+1)]
    if j%7==0: t[k+1]=t[k]
    if j%11==0: x[np.array([2,3,7])]=56
    if j%13==0: x=x.astype(np.float32)
    if j%17==0: x[3]=np.nan
    if j%19==0: t[-1]=np.inf
    periodic=j%83==0
    a=status(stock,x,t,k,periodic); b=status(fast,x,t,k,periodic)
    assert a==b,(j,a,b)
    pass_n+=(a[0]=='ok');fail_n+=(a[0]=='error')
print(json.dumps({'validation_controls':pass_n+fail_n,'accepted':pass_n,'rejected':fail_n}),flush=True)

x=np.arange(108000,dtype=float)/360
y=(np.load(d/'ecg.dat')['ecg'].astype(float)-1024)/200
t=np.r_[[x[0]]*4,x[4:-1:4],[x[-1]]*4]
ans=[]
def hash1(x):return hashlib.sha256(np.asarray(x,dtype='<f8').tobytes()).hexdigest()
for name,fn in [('stock-fpcheck',stock),('sorted-fpcheck',fast)]:
    bs.fpcheck=fn
    gate=[];full=[];cases=[]
    for _ in range(5):
        s=time.perf_counter(); fn(x,t,3);gate.append(1000*(time.perf_counter()-s))
        with warnings.catch_warnings(record=True) as w:
            s=time.perf_counter(); b=make_lsq_spline(x,y,t,method='norm-eq')
            full.append(1000*(time.perf_counter()-s))
        cases.append((hash1(b.c),hash1(b(x)),[str(item.message) for item in w]))
    assert all(v==cases[0] for v in cases)
    ans.append(cases[0])
    print(json.dumps(dict(gate=name,preload=Path(os.environ.get('LD_PRELOAD','')).name,gate_ms=float(np.median(gate)),full_normeq_ms=float(np.median(full)),result=cases[0])),flush=True)
assert ans[0]==ans[1]
