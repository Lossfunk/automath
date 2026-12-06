import random
import warnings
import time
import statistics
import numpy as np
import pandas as pd
from exact import generate_even_range, install_local_replay

def grid(a,b,k):
    if k<=0:return []
    if k==1:return [a]
    # Independent barycentric numerator; Python ints hold the full numerator.
    return [(a*(k-1-i)+b*i)//(k-1) for i in range(k)]

def ts(i):return pd.Timestamp(i,unit="ns")
rng=random.Random(1152026)
ticked=0
for j in range(9000):
    p=rng.randint(2,300) if j%5 else rng.randint(0,300)
    a=rng.randint(-(2**63-1),2**63-1)
    if j%3==0:b=rng.randint(-(2**63-1),2**63-1)
    elif j%3==1:b=max(-(2**63-1),min(a+rng.randint(-1000,1000),2**63-1))
    else:b=max(-(2**63-1),min(a+rng.randint(-10**14,10**14),2**63-1))
    ref=grid(a,b,p)
    got=generate_even_range(a,b,p)
    assert got.tolist()==ref
    assert got.dtype==np.int64 and got.flags.c_contiguous
    if p>=2:assert got[0]==a and got[-1]==b
    ticked+=p
print(ticked,"native integer tick values match independent big-int oracle")

stock_dt=pd.date_range
base_normal=stock_dt("2003-01-01","2006-01-01",periods=4)
base_daily=stock_dt("2025-03-08","2025-03-10",freq="D",tz="America/New_York")
base_timedelta=pd.timedelta_range(pd.Timedelta(-2,"ns"),pd.Timedelta(1,"ns"),periods=3,unit="ns")
base_tz=stock_dt("2025-03-09","2025-03-10",periods=2,tz="America/New_York")
install_local_replay()

a=ts(1577836800000000001);b=ts(1609459200000000003)
x0,x1,x2=grid(a.value,b.value,3)
for incl, want in (("both",[x0,x1,x2]),("left",[x0,x1]),("right",[x1,x2]),("neither",[x1])):
    assert pd.date_range(a,b,periods=3,unit="ns",inclusive=incl).asi8.tolist()==want
assert pd.date_range(ts(0),ts(30),periods=23,unit="ns").asi8.tolist()==grid(0,30,23)
idx=pd.interval_range(a,b,periods=2)
assert idx.right[-1]==b
assert pd.cut(pd.DatetimeIndex([b-pd.Timedelta(2,"ns"),b-pd.Timedelta(1,"ns"),b]),idx).codes.tolist()==[1,1,1]
with warnings.catch_warnings():
    warnings.simplefilter("error")
    for l,r in [(pd.Timestamp("1700-01-01").as_unit("ns"),
                pd.Timestamp("2100-01-01").as_unit("ns")),
                (pd.Timestamp.min,pd.Timestamp.max)]:
        want=grid(l.value,r.value,3)
        assert pd.date_range(l,r,periods=3,unit="ns").asi8.tolist()==want
        assert pd.date_range(r,l,periods=3,unit="ns").asi8.tolist()==want[::-1]

assert pd.date_range(a,b,periods=0,unit="ns").size==0
assert pd.date_range(a,b,periods=1,unit="ns").asi8.tolist()==[a.value]
assert pd.date_range(a,b,periods=1,unit="ns",inclusive="right").size==0
assert pd.date_range(a,a,periods=4,unit="ns",inclusive="neither").asi8.tolist()==[a.value]*2
assert pd.date_range("2003-01-01","2006-01-01",periods=4).equals(base_normal)
assert pd.date_range("2025-03-08","2025-03-10",freq="D",tz="America/New_York").equals(base_daily)
assert pd.date_range("2025-03-09","2025-03-10",periods=2,tz="America/New_York").equals(base_tz)
assert pd.timedelta_range(pd.Timedelta(-2,"ns"),pd.Timedelta(1,"ns"),periods=3,unit="ns").equals(base_timedelta)
for u in ("s","ms","us","ns"):
    left=pd.Timestamp(0,unit=u);right=pd.Timestamp(30,unit=u)
    assert pd.date_range(left,right,periods=23,unit=u).asi8.tolist()==grid(0,30,23)
print("Native interval/trim edge cases, date units, TZ/DST and untouched timedelta path passed")
for p in (1000,1000000):
    for r in (0,13):
        a=1577836800000000000;d=1001*(p-1)+r
        fns=[lambda: np.linspace(0,d,p,dtype="i8")+a,
             lambda: generate_even_range(a,a+d,p)]
        times=[[],[]]
        for rep in range(11):
            for j in (rep%2,1-rep%2):
                t=time.perf_counter_ns(); z=fns[j](); times[j].append((time.perf_counter_ns()-t)/1e6)
        print(p,r,"legacy and exact kernel medians ms",*[round(statistics.median(t),4) for t in times])
