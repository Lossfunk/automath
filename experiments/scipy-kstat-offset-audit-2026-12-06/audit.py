"""Independent rational oracle and native kstat replay. Finite 1-D inputs only."""
from fractions import Fraction
from hashlib import sha256
from math import comb, fsum, lcm
import pathlib, random, warnings
from urllib.request import urlretrieve
import numpy as np
import scipy
from scipy import stats

files={
'Michelso':('68cad435641539ca020adafb4c9a6b7fcc4fefe1d6ab8f2af8fb858d4f1b12ab',100),
'Lew':('081b231f686d01fa00247b8072909206947c8321bd62e060d9aaae5f4866c44e',200),
'NumAcc4':('ca310dc767f5130f980f8280bbe69e26ba414a4d85a89fc11b6c767b828e5fe4',1001)}
def load(name):
    f=pathlib.Path(name+'.dat')
    if not f.exists():urlretrieve('https://www.itl.nist.gov/div898/strd/univ/data/'+f.name,f)
    sig,n=files[name]
    assert sha256(f.read_bytes()).hexdigest()==sig
    lines=f.read_text().split('Data: Y\n',1)[1].splitlines()[1:]
    x=[Fraction(w) for line in lines for w in line.split()]
    assert len(x)==n
    return x
def shape(n,m2,m3,m4):
    return n*m2/(n-1), n*n*m3/((n-1)*(n-2)), n*n*((n+1)*m4-3*(n-1)*m2*m2)/((n-1)*(n-2)*(n-3))
def exact(x):
    n=len(x)
    mu=sum(x)/n
    d=[a-mu for a in x]
    m2,m3,m4=[sum(a**p for a in d)/n for p in [2,3,4]]
    return shape(n,m2,m3,m4)
def values(a):
    if a.dtype.kind in 'iu':return [Fraction(int(t)) for t in a]
    return [Fraction.from_float(float(t)) for t in a]
def shifted(x):
    if x.ndim!=1 or len(x)<4 or x.dtype.kind not in 'iuf' or not np.all(np.isfinite(x)) or x.dtype.itemsize>8:
        raise ValueError('finite 1-D numeric arrays of at least four observations, up to 64-bit dtype')
    a=x[0]
    if x.dtype.kind=='i':
        z=x.astype(np.int64,copy=False)
        # Signed subtraction after widening narrower types; Python integer fallback for extremes.
        if int(z.max())-int(z.min())<=np.iinfo(np.int64).max:
            return (z-a).astype(np.float64)
    if x.dtype.kind in 'iu':
        return np.fromiter((int(v)-int(a) for v in x),dtype=np.float64,count=len(x))
    y=x.astype(np.float64)
    with np.errstate(over='raise',invalid='raise'):
        return y-y[0]
def center(x,origin=True):
    d=shifted(x) if origin else x.astype(np.float64)
    r=d-fsum(d)/len(d)
    with np.errstate(over='raise',invalid='raise'):
        m=[fsum(r**p)/len(d) for p in [2,3,4]]
    return shape(len(d),*m)
def stock(x):
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",RuntimeWarning)
        return tuple(float(stats.kstat(x,n=j)) for j in [2,3,4])

def stats_var2(n,ks):
    k2,_,k4=ks
    return (2*n*k2*k2+(n-1)*k4)/(n*(n+1))

def block(xs):
    a=xs[0];v=[x-a for x in xs]
    return a,[sum(x**p for x in v) if p else len(v) for p in range(5)]
def merge(A,B):
    a,P=A;b,Q=B
    d=b-a
    return a,[P[j]+sum(comb(j,i)*d**(j-i)*Q[i] for i in range(j+1)) for j in range(5)]
def merged(x,parts):
    # Convert every original value exactly to the same fixed-point integer grid.
    D=lcm(*(z.denominator for z in x));v=[int(z*D) for z in x]
    start=0;out=None
    for size in parts:
        b=block(v[start:start+size]);start+=size
        out=b if out is None else merge(out,b)
    assert start==len(v)
    _,p=out;n=p[0];s=p[1]
    M=[Fraction(sum(comb(j,i)*n**i*(-s)**(j-i)*p[i] for i in range(j+1)),
                 n**(j+1)*D**j) for j in [2,3,4]]
    return shape(n,*M)
def row(s,a):
    v=values(a);ref=exact(v)
    print(s,'N',len(a),a.dtype,flush=True)
    for name,o in [('native',stock(a)),('cast-first native formula',stock(a.astype(np.float64))),
              ('direct mean then center',center(a,False)),('origin then center',center(a)),('exact binary/int',ref)]:
        print(" ",name,*(f'{float(y):.12g}' for y in o), 'var(k2)',f'{stats_var2(len(a),o):.12g}' if name!='exact binary/int' else f'{float(stats_var2(len(a),o)):.12g}')
    fast=center(a)
    assert all(abs(float(k)-float(q)) <= 2e-12*max(abs(float(q)),float(abs(ref[0])**(i/2)))
               for i,(k,q) in enumerate(zip(fast,ref),2)), s
    p=[11]*(len(v)//11);r=len(v)%11
    if r:p.append(r)
    assert merged(v,p)==ref
    assert merged(v[::-1],p)==ref
    raw=stock(a)
    if s in files:
        nv=float(stats.kstatvar(a,n=2))
        assert np.isclose(nv,float(stats_var2(len(a),raw)),rtol=1e-14,atol=0.0)
        print(' direct native kstatvar(2)',format(nv,'.12g'))
    print(' raw k4 relative error',f'{(raw[2]-float(ref[2]))/abs(float(ref[2])):.12g}' if ref[2] else 'n/a',flush=True)
if __name__=='__main__':
    print('scipy',scipy.__version__,'numpy',np.__version__,flush=True)
    for n in files:
        d=load(n);a=np.array(list(map(float,d)),dtype=np.float64)
        row(n,a)
        print(' decimal exact',*map(float,exact(d)),flush=True)
    for name,a in [
      ('int64 low bits',np.array(2**60+np.array([0,1,2,4,8],np.int64))),
      ('negative int64 origin',np.array(-2**60+np.array([0,1,2,4,8],np.int64))),
      ('int64 extremes',np.array([-2**63,-2**63+1,0,2**63-1,2**63-2],np.int64)),
      ('binary64 raw-mean control',np.array(2**54+np.array([0,4,8,16,36],np.int64),dtype=np.float64)),
      ('float32 translated',np.array(2**24+np.array([0,2,4,8,18],np.int64),dtype=np.float32)),
      ('constant',np.ones(5)*0.125)]:
        row(name,a)
    rng=random.Random(612)
    for _ in range(2000):
        n=rng.randrange(4,18);p=rng.randrange(1,n)
        v=[Fraction(rng.randrange(-2**63,2**63),1<<rng.randrange(1,24)) for _ in range(n)]
        ref=exact(v)
        assert merged(v,[p,n-p])==ref and merged(v[::-1],[n-p,p])==ref
    print('4000 exact order/partition stress checks passed')
