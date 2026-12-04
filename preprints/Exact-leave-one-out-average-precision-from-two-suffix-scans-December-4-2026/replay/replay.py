import csv, ctypes, json, pathlib, sys, time, warnings
import h5py, numpy as np, scipy, sklearn
from scipy.stats import bootstrap as scipy_bootstrap
from scipy.special import ndtri, ndtr
from sklearn.metrics import average_precision_score
from itertools import combinations
lib=ctypes.CDLL(str(pathlib.Path(__file__).resolve().with_name("ap.so")))
vp=ctypes.c_void_p
lib.new_plan.argtypes=[ctypes.c_int,vp,vp]
lib.new_plan.restype=vp
lib.drop_plan.argtypes=[vp];lib.drop_plan.restype=None
lib.observed.argtypes=[vp];lib.observed.restype=ctypes.c_double
lib.jackknife.argtypes=[vp,vp,ctypes.c_int];lib.jackknife.restype=None
lib.bootstrap.argtypes=[vp,vp,ctypes.c_int,vp];lib.bootstrap.restype=None

def now(): return time.perf_counter()
class Plan:
    def __init__(self,y,s):
        self.y=np.ascontiguousarray(y,dtype=np.int32)
        self.s=np.ascontiguousarray(s,dtype=np.float64)
        assert self.y.shape==self.s.shape and np.all(np.isfinite(self.s))
        self.p=lib.new_plan(self.y.size,self.y.ctypes.data,self.s.ctypes.data)
    def close(self):
        lib.drop_plan(self.p)
    def point(self):return lib.observed(self.p)
    def jack(self,linear):
        out=np.empty(len(self.y))
        lib.jackknife(self.p,out.ctypes.data,int(linear))
        return out
    def boot(self,draws):
        out=np.empty(len(draws))
        lib.bootstrap(self.p,draws.ctypes.data,len(draws),out.ctypes.data)
        return out

def interval(jack,boot,obs):
    v=jack.mean()-jack
    s=np.sum(v**2)
    lt=int(np.count_nonzero(boot<obs)); le=int(np.count_nonzero(boot<=obs))
    if s==0 or lt+le==0 or lt+le==2*len(boot):
        return (np.array([float("nan")]*2), (lt,le), float("nan"))
    ag=np.sum(v**3)/(6*s**1.5)
    z=ndtri((lt+le)/(2*len(boot)))
    a=z+ndtri([0.025,0.975])
    with np.errstate(invalid='ignore',divide='ignore'):
        p=ndtr(z+a/(1-ag*a))
    if not np.all(np.isfinite(p)):return (np.array([float("nan")]*2),(lt,le),ag)
    return (np.quantile(boot,p), (lt,le), ag)

with open("experiments.csv","r") as f:
    FOLD={(x['dataset'],x['model']):(x['tabrepo_fold'],int(x['test_size'])) for x in csv.DictReader(f)}
def data(name,models):
    with h5py.File("cal.h5", 'r') as f:
        a=f[name][models[0]]
        b=f[name][models[1]]
        ya=a['labels_test'][:];yb=b['labels_test'][:]
        assert np.array_equal(ya,yb)
        assert set(np.unique(ya))=={0,1}
        assert FOLD[name,models[0]]==FOLD[name,models[1]]==('0',len(ya))
        return ya,a['probas_test'][:].astype(np.float64),b['probas_test'][:].astype(np.float64)

def native(y,x,z,nb,seed,linear,batch=32,boot=True):
    a,b=Plan(y,x),Plan(y,z)
    s=now();j=a.jack(linear)-b.jack(linear); tj=now()-s
    m=a.point()-b.point()
    mboot=[]
    s=now()
    rng=np.random.default_rng(seed)
    if boot:
        for i in range(0,nb,batch):
            ix=rng.integers(0,len(y),size=(min(batch,nb-i),len(y)),dtype=np.int64)
            mboot.append(a.boot(ix)-b.boot(ix))
        dr=np.concatenate(mboot)
        u=interval(j,dr,m)
    else:
        dr=np.empty(0);u=None
    tb=now()-s
    a.close();b.close()
    return j,dr,m,u,tj,tb

def stock(y,x,z,nb,seed):
    j=[]
    def stat(yy,xx,zz):
        sc=average_precision_score(yy,xx)-average_precision_score(yy,zz)
        if len(yy)==len(y)-1:j.append(sc)
        return sc
    obs=stat(y,x,z)
    s=now()
    r=scipy_bootstrap((y,x,z),stat,paired=True,vectorized=False,rng=np.random.default_rng(seed),
        n_resamples=nb,batch=32,confidence_level=.95,method="BCa")
    elapsed=now()-s
    return np.asarray(j),r.bootstrap_distribution,obs,np.array(r.confidence_interval),elapsed

def report():
    cases=[('APSFailure',('CatBoost','LightGBM')),
           ('Run_or_walk_information',('CatBoost','LightGBM')),
           ('APSFailure',('RandomForest','ExtraTrees'))]
    print("versions",np.__version__,scipy.__version__,sklearn.__version__,flush=True)
    for k,(name,ms) in enumerate(cases):
        y,x,z=data(name,ms);seed=71033+k
        j0,dr0,m0,stockci,st=stock(y,x,z,999,seed)
        print(json.dumps(dict(case=name,models=ms,n=len(y),positives=int(y.sum()),tie_levels=[len(np.unique(x)),len(np.unique(z))],
             stock_ms=1000*st,delta=m0,jack_min=float(j0.min()),jack_max=float(j0.max()),flips=int(np.sum(np.sign(j0)!=np.sign(m0))),
             scipy_ci=stockci.tolist())),flush=True)
        for nb in (999,9999):
            times=[[],[]];jtimes=[[],[]];btimes=[[],[]]
            for rep in range(5):
                for k2 in range(2):
                    m=(rep+k2)%2;s=now()
                    out=native(y,x,z,nb,seed,bool(m))
                    times[m].append(now()-s);jtimes[m].append(out[4]);btimes[m].append(out[5])
                    if m: fast=out
                    else: slow=out
                assert np.allclose(slow[0],fast[0],atol=2e-13,rtol=0)
                assert np.array_equal(slow[1],fast[1]) and slow[2]==fast[2]
                assert slow[3][1]==fast[3][1]
                assert np.allclose(slow[3][0],fast[3][0],atol=2e-12,rtol=0)
            jf,bf,thet,ifast,_,_=fast
            fix=interval(jf,dr0,m0)
            assert len(j0)==len(y) and np.allclose(jf,j0,atol=2e-13,rtol=0)
            assert np.allclose(fix[0],stockci,atol=2e-12,rtol=0)
            maxboot=float(np.max(np.abs(dr0-bf[:999])))
            assert maxboot<2e-12
            print(json.dumps(dict(case=name,models=ms,NB=nb,
                          all_ms=(1000*np.median(times,axis=1)).tolist(),
                          jack_ms=(1000*np.median(jtimes,axis=1)).tolist(),
                          boot_and_interval_ms=(1000*np.median(btimes,axis=1)).tolist(),
                          max_jack_disagree=float(np.max(np.abs(jf-j0))),max_boot_disagree=maxboot,
                          stock_counts=fix[1],native_prefix_counts=interval(jf,bf[:999],thet)[1],
                          native_ci=ifast[0].tolist(),native_counts=ifast[1],retained_scipy_ci=fix[0].tolist())),flush=True)

def controls():
    rng=np.random.default_rng(85618)
    maxerr=0.
    for k in range(240):
        n=int(rng.integers(2,46));K=int(rng.integers(1,8))
        y=rng.integers(0,2,n,dtype=np.int32);x=rng.integers(-K,K+1,n)
        if k%7==0:y[:]=0;y[-1]=k%2
        if k%11==0:y[:]=1
        a=Plan(y,x)
        j=a.jack(True);s=a.jack(False)
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore",message="No positive class found")
            ref=np.array([average_precision_score(np.delete(y,i),np.delete(x,i)) for i in range(n)])
            d=rng.integers(0,n,size=(21,n),dtype=np.int64)
            bootref=np.array([average_precision_score(y[i],x[i]) for i in d])
        assert np.allclose(j,ref,atol=2e-13,rtol=0) and np.allclose(s,ref,atol=2e-13,rtol=0)
        assert np.allclose(a.boot(d),bootref,atol=2e-13,rtol=0)
        maxerr=max(maxerr,np.max(np.abs(j-ref)))
        a.close()
    print("240 synthetic controls, including ties and no remaining positive rows; max jack error",maxerr)

if __name__=="__main__":
    if sys.argv[1]=="test":controls()
    else:report()
