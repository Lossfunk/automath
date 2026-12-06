import numpy as np
import dask.array as da
from flox import groupby_reduce

NAT=np.iinfo(np.int64).min
B=1<<32

def encode(x,split=32):
    good=x!=NAT
    a=np.where(good,x,0)
    low=a&((1<<split)-1)
    return np.stack((a>>split,low,good.astype(np.int64)))

def final(res,rounding):
    h,l,n=res
    safe=np.maximum(n,1)
    qh,rh=np.divmod(h,safe)
    ql,rl=np.divmod(l,safe)
    # rh*B+rl is bounded because at most 2^31 elements enter any group.
    u,remainder=np.divmod(rh*B+rl,safe)
    out=qh*B+ql+u
    if rounding=="nearest_even":
        over=(2*remainder>safe) | ((2*remainder==safe) & ((out&1)!=0))
        out=out+over
    elif rounding!="floor":
        raise ValueError("rounding must be floor or nearest_even")
    return np.where(n>0,out,NAT)

def exact_group_mean(arr,labels,groups,rounding="nearest_even"):
    """Skip NaT and round the exact average at the end. Fixed one-dimensional int labels."""
    if arr.dtype!=np.dtype('datetime64[ns]') or arr.ndim!=1 or arr.shape!=labels.shape:
        raise ValueError("expected 1D datetime64[ns] and matching labels")
    if arr.size>2**31:
        raise ValueError("two-limb sums require at most 2^31 total samples")
    t=arr.view(np.int64)
    if isinstance(t,da.Array):
        limbs=da.map_blocks(encode,t,new_axis=0,chunks=((3,),t.chunks[0]),
            dtype=np.int64,meta=np.empty((0,0),dtype=np.int64))
    else:
        limbs=encode(t)
    sums,keys=groupby_reduce(limbs,labels,func='sum',expected_groups=groups,
         fill_value=0,dtype=np.int64,method='map-reduce',engine='flox' if isinstance(t,da.Array) else 'numpy')
    return final(sums,rounding).view('datetime64[ns]'),keys
