from importlib.metadata import version
import numpy as np,xarray as xr
import dask,dask.array as da
import flox
print(*(version(p) for p in ('xarray','dask','flox','numpy-groupies','numpy')))
M=int(np.datetime64('2025-01-01','ns').view(np.int64));bad=-2**63
data=np.array([M+1,M+3,M+15,bad,M+19,bad],np.int64).view('datetime64[ns]')
label=[0,0,1,1,1,2]
for inp in ('numpy','dask'):
    a=xr.DataArray(da.from_array(data,chunks=2) if inp=='dask' else data,dims=['packet'],coords={'station':('packet',label)})
    for use in (True,False):
        for skip in (True,False):
            try:
                with xr.set_options(use_flox=use):
                    out=a.groupby('station').mean(skipna=skip).compute().values
                    print(inp,use,skip,out,out.view(np.int64))
            except Exception as e:
                print(inp,use,skip,type(e).__name__,str(e)[:220])
for scheme in ('map-reduce','cohorts','blockwise'):
    try:
        r,g=flox.groupby_reduce(da.from_array(data,chunks=2),np.array(label),func='nanmean',method=scheme)
        print(scheme,r.compute().view(np.int64),g)
    except Exception as e:print(scheme,type(e).__name__,str(e)[:150])
