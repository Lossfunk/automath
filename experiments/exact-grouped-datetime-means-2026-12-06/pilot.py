import numpy as np, numpy_groupies as ng, flox
M=np.datetime64('2025-01-01','ns').view(np.int64)
bad=np.iinfo(np.int64).min
print(flox.__version__,ng.__version__,np.__version__)
for ints in ([M+1,M+3],[M+1,bad,M+3],[M+513,M+517],[-2**63+1,2**63-1],[-2**63+1,2**63-1,-2]):
    t=np.asarray(ints,dtype=np.int64).view('datetime64[ns]')
    x=np.zeros(len(t),dtype=np.int64)
    y=[int(i) for i in ints if i!=bad]
    print('integers',ints,'exact nanmean floor',sum(y)//len(y))
    for name,f in [('flox.numpy',lambda: flox.groupby_reduce(t,x,func='nanmean',engine='numpy')[0]),
                   ('flox.flox',lambda: flox.groupby_reduce(t,x,func='nanmean',engine='flox')[0]),
                   ('numpy_groupies',lambda: ng.aggregate(x,t,func='nanmean'))]:
        try: print(name,f().view(np.int64))
        except Exception as e: print(name,type(e).__name__,e)
