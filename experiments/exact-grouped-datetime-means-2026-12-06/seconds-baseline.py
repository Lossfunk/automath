"""Stronger exact native-Dask baseline for inputs known to be whole seconds."""
from importlib.metadata import version
from time import perf_counter
from statistics import median
import numpy as np
import dask,dask.array as da
from flox import groupby_reduce
from exact_datetime import exact_group_mean,NAT
from benchmark import reference

SECOND=1000000000

def enc_whole_seconds(x):
    good=x!=NAT
    v=np.where(good,x,0)
    sec,rest=np.divmod(v,SECOND)
    if rest.any():raise ValueError("not a whole-second file")
    return np.stack([sec,good.astype(np.int64)])

def seconds_baseline(t,g,groups):
    ticks=t.view(np.int64)
    two=da.map_blocks(enc_whole_seconds,ticks,new_axis=0,chunks=((2,),ticks.chunks[0]),
            dtype=np.int64,meta=np.empty((0,0),dtype=np.int64))
    sums,_=groupby_reduce(two,g,func='sum',expected_groups=groups,
        fill_value=0,dtype=np.int64,method='map-reduce',engine='flox')
    ss,n=sums
    k=np.maximum(n,1)
    q,r=np.divmod(ss,k)
    a,b=np.divmod(r*SECOND,k)
    ticks=q*SECOND+a
    away=(2*b>k)|((2*b==k)&((ticks&1)!=0))
    return da.where(n>0,ticks+away,NAT).view('datetime64[ns]')

def main():
    a=np.load('pickup.npz')
    g=a['g'];groups=np.arange(g.max()+1)
    t=a['t'];t[::19]=NAT
    exact=reference(t,g,len(groups))
    x=da.from_array(t.view('datetime64[ns]'),chunks=131072)
    ms={}
    with dask.config.set(scheduler='threads',num_workers=4):
        for i in range(7):
            fs=[('two_limb',lambda:exact_group_mean(x,g,groups)[0]),
                ('whole_seconds',lambda:seconds_baseline(x,g,groups))]
            if i%2:fs.reverse()
            for name,f in fs:
                start=perf_counter()
                z=f();out=z.compute()
                ms.setdefault(name,[]).append(1000*(perf_counter()-start))
                assert np.array_equal(out.view(np.int64),exact)
            print(i,{k:round(v[-1],3) for k,v in ms.items()},flush=True)
        print('median ms',{k:round(median(v),3) for k,v in ms.items()},flush=True)
if __name__=='__main__':main()
