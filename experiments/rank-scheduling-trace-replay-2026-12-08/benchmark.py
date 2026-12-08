"""Offline single-machine batch replay; not a production-cluster speed claim."""
import gzip, zipfile, math, sys
from collections import defaultdict
from pathlib import Path
import numpy as np

def extract():
    p=Path(__file__).parent
    for name in ('sdsc','meta'):
        data=[]; pub=None
        if name=='sdsc':
            file=gzip.open(p/'SDSC-SP2.swf.gz','rb')
        else:
            pub=zipfile.ZipFile(p/'meta2023.zip')
            file=pub.open('metacentrum-2023.swf')
        with file as stream:
            for line in stream:
                if line.startswith(b';'): continue
                z=line.split()
                if len(z)<18: continue
                # Zero-based official SWF columns. Meta status is deliberately unused.
                if z[4]!=b'1' or z[7]!=b'1':continue
                if name=='sdsc' and z[10]!=b'1':continue
                if name=='meta' and (len(z)<21 or z[18]!=b'0'):continue
                t,x,user=int(z[1]),int(z[3]),int(z[8])
                soft=int(z[19]) if name=='meta' else user
                if t<0 or x<=0 or user<=0 or soft<=0:continue
                data.append((t,x,user,soft,int(z[0])))
        if pub is not None:pub.close()
        a=np.asarray(data,dtype=np.int64)
        a=a[np.lexsort((a[:,4],a[:,0]))]
        np.save(p/(name+'.npy'),a[:,:-1])
        print('accepted',name,len(a),flush=True)

def pairtotal(v):
    return np.dot(np.sort(v),np.arange(len(v)-1,-1,-1))

def normalized_cost(a,b,z,kind,c):
    a,z=np.asarray(a),np.asarray(z)
    aa=a[:,None]; bb=b[None,:]; zz=z[:,None]
    if kind=='exp':
        r=np.zeros(np.broadcast_shapes(zz.shape,bb.shape))
        np.divide(bb-zz,zz,out=r,where=zz>0)
        g=np.where(zz==0,1.,-np.expm1(-np.maximum(r,0)/c))
        mins=np.where(bb<=zz,bb,zz*(1+c*g))
        mix=aa*g+mins
    elif kind=='uniform':
        r=np.zeros(np.broadcast_shapes(zz.shape,bb.shape))
        np.divide(bb,zz,out=r,where=zz>0)
        t=np.clip(r,1.,1+c)
        g=(t-1)/c
        mins=(zz*(t*t-1)/2+bb*(1+c-t))/c
        mix=np.where(zz==0,aa,aa*g+mins)
    else: mix=aa*(zz<bb)+np.minimum(zz,bb)
    return np.sum(mix)

def methods(x,fore,ix,truth):
    unknown_mask=np.ones(len(x),dtype=bool);unknown_mask[ix]=False
    k=ix[np.lexsort((ix,-fore[ix]))]
    a=x[k].astype(np.float64); y=fore[k].astype(np.float64); b=x[unknown_mask].astype(np.float64)
    B=len(a); n=len(x); U=n-B
    opt=x.sum()+pairtotal(x)
    base=float(x.sum()+np.dot(np.arange(B),a)+2*pairtotal(b))
    out={'_opt':float(opt)}
    def value(z,kind='',par=None):return (base+normalized_cost(a,b,z,kind,par))/opt
    s=(3*np.arange(1,B+1))//2-1
    z=y[np.minimum(s,B-1)].copy();z[s>=B]=0
    out['rank-smooth']=value(np.maximum(y/400,z),'uniform',.02)
    if truth:
        s=np.array([math.isqrt(2*t*t) for t in range(B)])
        z=y[np.minimum(s,B-1)].copy();z[s>=B]=0
        out['rank-sharp']=value(z)
    out['rr']=(x.sum()+2*pairtotal(x))/opt
    out['switch-0']=value(y)
    mixprob=2*U/(n*(n+3)-2*B)
    out['rtc-switch']=(1-mixprob)*out['switch-0']+mixprob*(n+1)*x.sum()/2/opt
    for rho in (.02,.05,.1,.25,.5,1,2/B):
        out[f'switch-{rho:.6f}']=value(y,'exp',rho)
    # Natural operational extension of CRRR to a forecast ordering:
    # unknowns retain attained progress if the next predicted block is shorter than the clock.
    t=np.maximum.accumulate(np.r_[0.,a[:0:-1]])[::-1]
    mx=np.where(b[None,:]<=t[:,None],b[None,:],
            np.where(a[:,None]<=t[:,None],a[:,None]+t[:,None],2*np.minimum(a[:,None],b[None,:])))
    out['crrr']=float(base+mx.sum())/opt
    return out

def benchmark():
    p=Path(__file__).parent
    for domain in ('sdsc','meta'):
        data=np.load(p/(domain+'.npy'))
        for n in (64,128):
            by=defaultdict(list)
            nb=len(data)//n
            chosen=np.unique(np.linspace(0,nb-1,min(400,nb),dtype=int))
            for ix in chosen:
                window=data[ix*n:(ix+1)*n]
                for f in (.25,.5,.75):
                    for mode in (('perfect','wall','soft') if domain=='meta' else ('perfect','wall')):
                        rng=np.random.default_rng(np.random.SeedSequence([810492,n,ix,int(f*100)]))
                        x=window[:,1]
                        values=window[:,{'perfect':1,'wall':2,'soft':3}[mode]]
                        eyes=rng.choice(n,int(f*n),replace=False)
                        v=methods(x,values,eyes,mode=='perfect')
                        by[(f,mode)].append(v)
            for (f,mode), rows in by.items():
                cand='rank-sharp' if mode=='perfect' else 'rank-smooth'
                keys=[k for k in rows[0] if not k.startswith(('rank','_'))]
                split=len(rows)//2
                train,test=rows[:split],rows[split:]
                wtrain=np.array([z['_opt'] for z in train])
                wtest=np.array([z['_opt'] for z in test])
                def pooled(zs,w,k):
                    return np.dot(w,np.array([z[k] for z in zs]))/w.sum()
                best=min(keys,key=lambda k:pooled(train,wtrain,k))
                testbest=min(keys,key=lambda k:pooled(test,wtest,k))
                a=np.array([z[cand] for z in test]);b=np.array([z[best] for z in test])
                safer=np.array([z[testbest] for z in test])
                assert np.isfinite(a).all() and np.isfinite(b).all()
                d=(a-b)/b
                dc=(a-safer)/safer
                print(domain,n,f,mode,len(test),best,testbest,
                       'cand/OPT %.6f trainbase/OPT %.6f testbase/OPT %.6f gain %.4f%% gain_vs_best_test %.4f%% p95reg %.4f%% p95reg_vs_best_test %.4f%%' %
                    (pooled(test,wtest,cand),pooled(test,wtest,best),pooled(test,wtest,testbest),
                    100*(1-np.dot(wtest,a)/np.dot(wtest,b)),
                    100*(1-np.dot(wtest,a)/np.dot(wtest,safer)),100*np.quantile(d,.95),100*np.quantile(dc,.95)),flush=True)
if __name__=='__main__':
    extract() if len(sys.argv)>1 and sys.argv[1]=='extract' else benchmark()
