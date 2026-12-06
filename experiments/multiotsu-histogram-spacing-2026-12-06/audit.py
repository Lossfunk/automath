import argparse
from fractions import Fraction
import hashlib
from importlib.metadata import version
from itertools import combinations
from statistics import median
from time import perf_counter
import numpy as np
from skimage import data, filters
import ckwrap

def cost_tables(x,w):
    x=[int(i) for i in x];w=[int(i) for i in w]
    p=[0]; q=[0]; r=[0]
    for a,b in zip(x,w):
        p.append(p[-1]+b);q.append(q[-1]+a*b);r.append(r[-1]+a*a*b)
    def s(a,b):
        n=p[b]-p[a];y=q[b]-q[a];z=r[b]-r[a]
        return Fraction(z*n-y*y,n) if n else Fraction(0)
    return s

def objective(x,w,thresholds):
    assert len(x)==len(w)
    a=0; out=Fraction(0); cost=cost_tables(x,w)
    for b in [*np.searchsorted(x,thresholds,side='right'),len(x)]:
        out+=cost(a,b);a=b
    return out

def exact(x,w,k):
    cost=cost_tables(x,w); m=len(x)
    table=[[(Fraction(0),())]+[(cost(0,j),()) for j in range(1,m+1)]]
    for i in range(2,k+1):
        prev=table[-1]
        row=[None]*i
        for j in range(i,m+1):
            row.append(min((prev[t][0]+cost(t,j),(*prev[t][1],int(x[t-1]))) for t in range(i-1,j)))
        table.append(row)
    return table[-1][-1]

def weighted(x,w,k):
    z=ckwrap.ckmeans(np.array(x,dtype=float),k,np.array(w,dtype=float),method='linear')
    labels=z.labels
    assert len(labels)==len(x) and np.all(np.diff(labels)>=0)
    return x[np.flatnonzero(np.diff(labels)>0)]

def native(x,w,k,kind):
    if kind.endswith('compact'):
        centers=x; counts=w
    else:
        centers=np.arange(int(x[0]),int(x[-1])+1)
        counts=np.zeros(len(centers), dtype=np.int64)
        counts[x-x[0]]=w
    if kind.startswith('fixed'):
        from fixed import _get_multiotsu_thresh_indices_lut as f
        p=np.ascontiguousarray(counts/counts.sum(),dtype=np.float32)
        return centers[f(p,k-1)]
    return filters.threshold_multiotsu(hist=(counts,centers),classes=k)

def show(x,w,k,kinds):
    val,sol=exact(x,w,k)
    print('oracle',sol,float(val),flush=True)
    for kind in kinds:
        z = weighted(x,w,k) if kind=='ckwrap' else native(x,w,k,kind)
        print(kind,tuple(map(int,z)),float(objective(x,w,z)),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--patch', action='store_true', help='Local native build of pinned kernel with PR first-bin fix')
    ap.add_argument('--slice', default=None)
    a=ap.parse_args()
    if a.patch:
        import pyximport
        pyximport.install(build_dir='.cython_build',setup_args={'include_dirs':[np.get_include()]},language_level=3)
    kinds=['compact','dense','ckwrap']+(['fixed-compact','fixed-dense'] if a.patch else [])
    print('scikit-image',version('scikit-image'),'ckwrap',version('ckwrap'),'numpy',np.__version__)
    x=np.array([0,100,200,201]);w=np.array([1,1,4,1])
    print('spacing fixture'); show(x,w,3,kinds)
    print('uniform control');show(np.array([0,100,200,300]),w,3,kinds)
    t=filters.threshold_multiotsu(np.array([0,1,2],dtype=np.uint16))
    assert tuple(t)==(0,1)
    print('gallery equality control',t,np.digitize([0,1,2],t),np.digitize([0,1,2],t,right=True))
    # Observed bin counts supplied in the public discussion in PR #8252.
    count=np.array([14807,2152,1241,806,410,198,250,142,68,108,66,72,48,6,66,84,30,66,83,109,12,0,0,6,0,6,24,24,12,12,0,6,24,0,6,12,0,24,0,30,12,12,42,18,36,18,42,38,66,84,30,54,42,24,28,72,84,30,30,31,13,48,334,302])
    print('DFT fixture',sum(count));idx=np.flatnonzero(count)
    show(idx,count[idx],5,kinds)
    for fn in [data.camera,data.coins,data.moon]:
        image=fn(); stats=[]
        for row,jj in enumerate(np.array_split(image,4,axis=0)):
            for col,crop in enumerate(np.array_split(jj,4,axis=1)):
                x,w=np.unique(crop,return_counts=True)
                if len(x)<4: continue
                val,sol=exact(x,w,3)
                compact=native(x,w,3,'compact')
                dense=native(x,w,3,'dense')
                ck=weighted(x,w,3)
                assert objective(x,w,ck)==val
                err=float(objective(x,w,compact)-val); dens=float(objective(x,w,dense)-val)
                p=lambda th: np.digitize(crop,th,right=True)
                label=np.count_nonzero(p(compact)!=p(dense))
                over=np.count_nonzero(p(compact)!=p(sol))
                fixed=native(x,w,3,'fixed-compact') if a.patch else compact
                stats.append((err,dens,int(label),int(over),crop.size,float(val),(row,col),
                              tuple(map(int,compact)),tuple(map(int,dense)),sol,
                              objective(x,w,fixed)>val))
        print('image',fn.__name__,'tiles',len(stats),'compact-vs-dense-different',sum(s[2]>0 for s in stats),
            'compact-suboptimal',sum(s[0]>0 for s in stats),'dense-suboptimal',sum(s[1]>0 for s in stats),
            'first-bin-fixed compact suboptimal',sum(s[-1] for s in stats) if a.patch else 'NA',
            'most differing labels [excess compact, excess dense, different, vs oracle, N, optimum, tile RC, Stock compact cuts, Stock dense cuts, exact cuts, fixed compact suboptimal]',max(stats,key=lambda s:s[2]),flush=True)
    if a.slice:
        image=np.load(a.slice)
        x,w=np.unique(image,return_counts=True)
        print('16-bit slice',image.shape,image.dtype,x[0],x[-1],len(x),hashlib.sha256(image.tobytes()).hexdigest(),flush=True)
        val,sol=exact(x,w,3)
        print('16-bit oracle',sol,str(val),float(val),flush=True)
        for kind in ['compact','ckwrap']+(['fixed-compact'] if a.patch else []):
            z = weighted(x,w,3) if kind=='ckwrap' else native(x,w,3,kind)
            err=objective(x,w,z)
            difference=np.count_nonzero(np.digitize(image,z,right=True)!=np.digitize(image,sol,right=True))
            print(kind,'cuts',z,'sse',float(err),'pixels differing',difference,flush=True)
            if kind=='ckwrap':assert err==val
        L=int(x[-1])-int(x[0])+1
        print('stock dense lookup length',L,'source array bytes',4*L*(L+1)//2,'not allocated',flush=True)
        t=[]
        for _ in range(9):
            then=perf_counter()
            x,w=np.unique(image,return_counts=True)
            cut=weighted(x,w,3)
            labels=np.digitize(image,cut,right=True)
            t.append(1e3*(perf_counter()-then))
        print('ckwrap full slice group+solve+labels ms',median(t),'cuts',cut,'class sizes',np.bincount(labels.ravel()),flush=True)
