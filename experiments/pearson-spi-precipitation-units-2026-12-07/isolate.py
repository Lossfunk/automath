import sys
sys.stdout.reconfigure(line_buffering=True)
from pathlib import Path
import inspect
import calendar
from datetime import date
import numpy as np
from climate_indices import indices, compute
from importlib.metadata import version
print('versions', *(version(x) for x in ['climate-indices','numpy','scipy']))
years=range(1991,2026)
monthdays=[(m,d) for m in range(1,13) for d in range(1,calendar.monthrange(2000,m)[1]+1)]
slot={md:i for i,md in enumerate(monthdays)}
def parse(path):
    a=np.full((len(years),366),np.nan)
    for l in path.open():
        y,m=int(l[11:15]),int(l[15:17])
        if not y in years or l[17:21]!='PRCP':continue
        for d in range(1,calendar.monthrange(y,m)[1]+1):
            s=21+(d-1)*8
            x=int(l[s:s+5])
            if x>=0 and l[s+6]==' ': a[y-years.start,slot[m,d]]=x
    return a
def cat(z):return (z[:,None] <= np.array([-1.,-1.5,-2.])).sum(axis=1)
def spi(x,c,dist,period,scale):
    return indices.spi(x*c,scale,dist,1991,1991,2020,period)
originals={n:getattr(compute,n) for n in ("_pearson_fit","_pearson_lost_valid_fraction")}
for n,f in originals.items():
    exec(inspect.getsource(f).replace("0.0005)", "0.0000005)"), compute.__dict__)
patched={n:getattr(compute,n) for n in originals}
for n,f in originals.items(): setattr(compute,n,f)
for path in sorted(Path('.').glob('USW*.dly')):
    print(path)
    arr=parse(path)
    monthly=np.array([[sum(arr[i,[slot[m,d] for d in range(1,calendar.monthrange(y,m)[1]+1)]]) for m in range(1,13)] for i,y in enumerate(years)])
    # For daily stride, the library uses uniform Gregorian leap-year slots.
    # Interpolate Feb. 29 in common years, as the documented adapter does.
    common=np.array([not calendar.isleap(y) for y in years])
    arr[common,slot[2,29]]=(arr[common,slot[2,28]]+arr[common,slot[3,1]])/2
    for mode,data,period,scale,fake in [
        ('monthly1',monthly,compute.Periodicity.monthly,1,np.zeros_like(monthly,dtype=bool)),
        ('monthly3',monthly,compute.Periodicity.monthly,3,np.zeros_like(monthly,dtype=bool)),
        ('daily30',arr,compute.Periodicity.daily,30, common[:,None] & (np.arange(366)[None,:]==slot[2,29])),
        ('daily1',arr,compute.Periodicity.daily,1, common[:,None] & (np.arange(366)[None,:]==slot[2,29])),
    ]:
        y=data.ravel()/10
        for dist in [indices.Distribution.pearson,indices.Distribution.gamma]:
            a,b=(spi(y,c,dist,period,scale) for c in (1.,.001))
            if dist == indices.Distribution.pearson:
                for n,f in patched.items(): setattr(compute,n,f)
                p = spi(y,.001,dist,period,scale)
                for n,f in originals.items(): setattr(compute,n,f)
                o=(np.isfinite(a)^np.isfinite(p))|((np.abs(a-p)>1e-7) & np.isfinite(a) & np.isfinite(p))
                print("PATCH",mode,"remains",sum(o & (np.arange(y.size)>=30*data.shape[1]) & ~fake.ravel()),"native",compute._native)
            good=np.isfinite(a)&np.isfinite(b)&(np.arange(y.size)>=30*data.shape[1])&~fake.ravel()
            av,bv=a[good],b[good]
            ch=cat(av)!=cat(bv)
            print(mode,dist, 'pairs',good.sum(),'changed scores',(abs(av-bv)>1e-7).sum(), 'dry categories changed',ch.sum(),'dry category moved up/down',sum(cat(av)<cat(bv)),sum(cat(av)>cat(bv)), 'severe/extreme flags changed',sum((av<=-1.5)!=(bv<=-1.5)), 'absolute max',np.max(abs(av-bv),initial=0))
            for i in np.flatnonzero(good)[ch][:3]:
                j,k=divmod(i,data.shape[1])
                print('  ',years[j],monthdays[k] if y.size>500 else k+1,("precip_on_date_mm",float(y[i])),float(a[i]),float(b[i]))
