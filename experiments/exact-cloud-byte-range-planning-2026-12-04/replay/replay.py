from pathlib import Path
import mmap,struct,hashlib,random,math,json,statistics,time
from planner import *

def open_cog(path):
    f=open(path,'rb'); data=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
    f.close()
    end={b'II':'<',b'MM':'>'}[data[:2]]
    def read(fmt,at):return struct.unpack_from(end+fmt,data,at)
    assert read('H',2)==(42,)
    i=read('I',4)[0]; tags={}
    for k in range(read('H',i)[0]):
        d=i+2+12*k
        tag,form,n=read('HHI',d)
        if tag not in {256,257,322,323,324,325}:continue
        t,L={3:('H',2),4:('I',4)}[form]
        p=d+8 if n*L<=4 else read('I',d+8)[0]
        tags[tag]=read(str(n)+t,p)
    w,h,tw,th=(tags[t][0] for t in (256,257,322,323))
    q=math.ceil(w/tw); r=math.ceil(h/th)
    ranges=[(a,a+b) for a,b in zip(tags[324],tags[325])]
    assert q*r==len(ranges)
    assert all(0<a<b<=len(data) for a,b in ranges)
    return data,r,q,ranges,(w,h,tw,th)

def replay(data,A,G):
    ours=hashlib.sha256()
    ref=hashlib.sha256()
    x=0
    for a,b in G:
        image=data[a:b]
        assert len(image)==b-a
        while x<len(A) and A[x][0]<b:
            u,v=A[x]
            assert a<=u<v<=b
            ours.update(image[u-a:v-a])
            ref.update(data[u:v])
            x+=1
    assert x==len(A)
    h=ours.hexdigest()
    assert h==ref.hexdigest()
    return h

def real():
    a,b=[open_cog(k+'.tif') for k in ('red','nir')]
    _,r,q,_,shape=a
    assert a[1:3]==b[1:3] and a[-1]==b[-1]
    rng=random.Random(1204);lim=16*1024**2
    results=[]
    for j in range(64):
        chips=[(rng.randrange(r-2),rng.randrange(q-1)) for _ in range(4)]
        ids=sorted({(x+dx)*q+y+dy for x,y in chips for dx in range(3) for dy in range(2)})
        objs=[sorted(C[3][i] for i in ids) for C in (a,b)]
        minK=sum(len(greedy(A,lim,10**18)) for A in objs)
        qK=sum(len(greedy(A,lim,64)) for A in objs)
        k=max(minK,(qK+1)//2)
        assert sum(map(len,objs))>=k
        ti=time.perf_counter()
        G=fixed(objs,lim,k);topt=time.perf_counter()-ti
        ti=time.perf_counter()
        gt,T=exhaustive_greedy(objs,lim,k);tgreed=time.perf_counter()-ti
        ti=time.perf_counter()
        best=oracle(objs,lim,k);toracle=time.perf_counter()-ti
        need=sum(map(cost,objs)); our=sum(map(cost,G))
        assert our==best and need<=our<=gt
        aa,bb=[replay(C[0],A,O) for C,A,O in zip((a,b),objs,G)]
        uu,vv=[replay(C[0],A,O) for C,A,O in zip((a,b),objs,T)]
        assert (aa,bb)==(uu,vv)
        results.append(dict(id=j,chips=chips,budget=k,greedy_k=sum(map(len,T)),needed=need,
             exact=our,greedy=gt,ms_exact=1000*topt,ms_greedy_tuning=1000*tgreed,ms_oracle=1000*toracle,
             sha256=[aa,bb]))
    return dict(shape=shape,batches=len(results),results=results,
        sums={k:sum(x[k] for x in results) for k in ('needed','exact','greedy','budget','greedy_k')},
        count_better=sum(x['greedy']>x['exact'] for x in results),
        median_rel_gain=statistics.median((x['greedy']-x['exact'])/x['greedy'] for x in results),
        methods_ms={k:statistics.median(x[k] for x in results) for k in ('ms_exact','ms_greedy_tuning','ms_oracle')})

def controls():
    rng=random.Random(777)
    screens=0
    for _ in range(500):
        cap=rng.randrange(7,35)
        o=[]
        for j in range(rng.randrange(1,4)):
            m=rng.randrange(1,13);r=[];p=0
            for _ in range(m):
                a=p+rng.randrange(0,9);p=a+rng.randrange(1,8);r.append((a,p))
            o.append(r)
        for k in range(sum(len(greedy(A,cap,10**18)) for A in o),sum(map(len,o))+1):
            gs=fixed(o,cap,k)
            assert sum(map(cost,gs))==oracle(o,cap,k)
            for A,G in zip(o,gs):
                assert all(sum(u<=a and b<=v for u,v in G)==1 for a,b in A)
            screens+=1
    return screens
if __name__=='__main__':
    print(json.dumps(dict(exact_targets_checked=controls(),**real()),indent=2))
