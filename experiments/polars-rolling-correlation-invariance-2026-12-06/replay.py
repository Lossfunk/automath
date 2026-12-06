#!/usr/bin/env python3
"""Stock Polars 2.2.0 and exact-integer moments on Seattle weather."""
import csv
import hashlib
import math
from decimal import Decimal
from pathlib import Path
import sys
import polars as pl

URL = 'https://raw.githubusercontent.com/vega/vega-datasets/main/data/seattle-weather.csv'
SHA256 = '0845078a290b48e3149ab8639966824110a251db4e06fc144c06ebb534af23be'
HERE = Path(__file__).resolve().parent

def rolling(x, y, w):
    return pl.DataFrame({'x': x, 'y': y}, schema={'x':pl.Float64,'y':pl.Float64}).select(
        pl.rolling_corr('x', 'y', window_size=w)).to_series().to_list()[w-1:]

def aggregate(x,y):
    return pl.DataFrame({'x': x, 'y': y}, schema={'x':pl.Float64,'y':pl.Float64}).select(pl.corr('x','y')).item()

def moments(x, y):
    # Exact moments for integer inputs, all multiplied by the window length.
    n = len(x)
    return (n*sum(a*b for a,b in zip(x,y))-sum(x)*sum(y),
            n*sum(a*a for a in x)-sum(x)**2, n*sum(b*b for b in y)-sum(y)**2)

def ref(x, y):
    c, vx, vy = moments(x,y)
    return c/math.sqrt(vx*vy) if vx and vy else math.nan

def centered_online(x, y):
    # Recurrence from the pinned PearsonState::insert_one, not a full two-stack port.
    mx=my=c=vx=vy=0.
    for i,(a,b) in enumerate(zip(x,y),1):
        dx,dy = a-mx,b-my
        f=1./i
        mx,my = mx+dx*f, my+dy*f
        vx,c,vy = vx+(a-mx)*dx, c+(a-mx)*dy, vy+(b-my)*dy
    return c,vx,vy

def finalize(c, vx, vy):
    product = vx*vy
    if product > 0 and math.isfinite(product) and product >= sys.float_info.min:
        return c/math.sqrt(product)
    if 0 < vx < math.inf and 0 < vy < math.inf:
        a,b = sorted([math.sqrt(vx),math.sqrt(vy)])
        return (c/a)/b
    return c/math.sqrt(product) if product > 0 else math.nan

def stats(xs, refs):
    f = [(a,b) for a,b in zip(xs,refs) if math.isfinite(b)]
    errs = [abs(a-b) for a,b in f if math.isfinite(a)]
    return {'defined':len(f), 'nan':sum(math.isnan(a) for a,b in f), 'zeros':sum(a==0 and b!=0 for a,b in f),
            'sign_flips':sum(a*b<0 for a,b in f), 'abs_err_gt_.01':sum(e>.01 for e in errs),
            'max_abs_err':max(errs,default=None)}

def main():
    print('Polars',pl.__version__)
    assert pl.__version__ == '2.2.0'
    for e in (-400,0,400):
        z=2.**e
        r=rolling([0.,z],[0.,z],2)[0]
        g=finalize(*centered_online([0.,z],[0.,z]))
        a=aggregate([0.,z],[0.,z])
        print('two-row',e,'stock',r,'aggregate',a,'guarded',g)
        assert (math.isnan(r) if e<0 else r == (1. if e==0 else 0.))
        assert abs(g-1)<1e-15
    for b in (0.,2.**40,2.**52):
        x,y=[b,b+1,b],[b+2,b,b+1]
        r=rolling(x,y,3)[0]
        corrected=rolling([a-b for a in x],[a-b for a in y],3)[0]
        print('three-row',b,'stock',r,'aggregate',aggregate(x,y),'shifted',corrected)
        assert abs(corrected+math.sqrt(3)/2)<1e-15
        if b==2.**52:
            assert r<-1
    for x,y in [([1.,1.],[0.,1.]),([0.,math.nan],[0.,1.]),([0.,math.inf],[0.,1.])]:
        assert math.isnan(rolling(x,y,2)[0])
        assert math.isnan(finalize(*centered_online(x,y)))
    raw=HERE/'seattle.csv'
    assert hashlib.sha256(raw.read_bytes()).hexdigest()==SHA256
    with raw.open(newline='') as f:
        data=list(csv.DictReader(f))
    x,y=([int(10*Decimal(row[k])) for row in data] for k in ('temp_min','temp_max'))
    for w in (3,7,30):
        refs=[ref(x[i:i+w],y[i:i+w]) for i in range(len(x)-w+1)]
        assert all((a is None) for a in pl.DataFrame({'x':x,'y':y}).select(
            pl.rolling_corr('x','y',window_size=w)).to_series().to_list()[:w-1])
        for e in (-400,0,400):
            s=2.**e
            a,b=[u*s for u in x],[v*s for v in y]
            r=stats(rolling(a,b,w),refs)
            g=stats([finalize(*centered_online(a[i:i+w],b[i:i+w])) for i in range(len(refs))],refs)
            native=stats(rolling([u/s for u in a],[v/s for v in b],w),refs)
            print('Seattle',w,e,'stock',r,'guarded recurrence',g,'native normalized',native)
            assert g['max_abs_err']<5e-15 and native['max_abs_err']<5e-15
            assert g['nan']==native['nan']==0
            if e==-400: assert r['nan']==r['defined']
            if e==400: assert r['zeros']==sum(math.isfinite(q) and q!=0 for q in refs)
        if w==30:
            for b in (2.**40,2.**52):
                a,e=[u+b for u in x],[v+b for v in y]
                r=stats(rolling(a,e,w),refs)
                f=stats(rolling([u-b for u in a],[v-b for v in e],w),refs)
                print('Seattle translation',b,'stock',r,'native shifted',f)
                assert f['max_abs_err']<5e-15 and f['nan']==0
if __name__ == '__main__':
    main()
