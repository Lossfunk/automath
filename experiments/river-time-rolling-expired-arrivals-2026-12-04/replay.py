"""Test River 0.27.0 on retained taxi events with explicitly simulated delays."""
from __future__ import annotations
import argparse,bisect,datetime as dt,difflib,inspect,json,random,textwrap
from pathlib import Path
import numpy as np
import pandas as pd
import river
from river import stats,utils

assert river.__version__=="0.27.0"
Stock=utils.TimeRolling
stock_function=inspect.unwrap(Stock.update)
stock_source=textwrap.dedent(inspect.getsource(stock_function))
entry="    self.obj.update(*args, **kwargs)"
assert stock_source.count(entry)==1
patch_source=stock_source.replace(entry,
"""    if t <= self._latest and self._latest - t >= self.period:
        return
"""+entry)
scope={}
exec(compile(patch_source,"<River 0.27.0 cutoff guard>","exec"),stock_function.__globals__,scope)
class Guarded(Stock):
    update=scope["update"]

class ExactFare:
    def __init__(self):
        self.n=0; self.cents=0
    def update(self,x):
        self.n+=1;self.cents+=int(x)
    def revert(self,x):
        self.n-=1;self.cents-=int(x)
    def get(self):
        return self.cents/self.n if self.n else 0.

BASE=dt.datetime(2024,1,17)
DAY=int(np.datetime64("2024-01-17T00:00:00","s").astype("int64"))
PROFILE={"ordered":0,"jitter_60s":0,"mixed_1pct":.01,"mixed_5pct":.05}
PERIODS=(300,3600)

def when(t):
    return BASE+dt.timedelta(seconds=t)

def controls():
    witnesses={}
    for t in (4,5,6):
        row={}
        for cls in (Stock,Guarded):
            m=cls(stats.Mean,period=dt.timedelta(minutes=5))
            m.update(10.,t=when(600))
            m.update(100.,t=when(t*60))
            row[cls.__name__]=m.get()
            assert m.get()==(55 if cls==Stock or t==6 else 10)
        witnesses[str(t)]=row
    trace=[(600,10),(240,100),(600,30),(540,70),(601,100),(900,9),(599,44)]
    rng=random.Random(92719)
    checked=0
    for trial in [trace]+[[(rng.randrange(500),rng.randrange(-500,500)) for _ in range(55)] for _ in range(120)]:
        m=Guarded(ExactFare,period=dt.timedelta(seconds=53 if trial is not trace else 300))
        P=int(m.period.total_seconds())
        rows=[];hi=-10**9
        for t,x in trial:
            rows.append((t,x)); hi=max(hi,t)
            it=[v for d,v in rows if hi-P<d<=hi]
            m.update(x,t=when(t))
            assert (m.obj.n,m.obj.cents)==(len(it),sum(it))
            checked+=1
    return dict(public_mean_cases=witnesses,brute_force_checked_prefixes=checked)

def prepare():
    d=pd.read_parquet("yellow-2024-01.parquet",columns=["tpep_dropoff_datetime","fare_amount"],engine="pyarrow")
    t=d["tpep_dropoff_datetime"].to_numpy().astype("datetime64[s]").astype("int64")
    v=d["fare_amount"].to_numpy(np.float64)
    mask=(t>=DAY)&(t<DAY+86400)&np.isfinite(v)&(v>=0)&(v<=200)
    ix=np.flatnonzero(mask)
    w=ix[np.argsort(t[ix],kind="stable")]
    tx=t[w]-DAY; cents=np.rint(100*v[w]).astype(np.int64)
    assert np.all(np.diff(tx)>=0)
    np.savez("trip-events.npz",t=tx,cents=cents)
    return dict(parquet_rows=len(d),replay_rows=len(w),dropped_filtered_day=int(np.sum((t>=DAY)&(t<DAY+86400)))-len(w))

def load_replay(profile,seed):
    with np.load("trip-events.npz") as d:
        t=d["t"];v=d["cents"]
    rng=np.random.default_rng(seed)
    delay=np.zeros(len(t),dtype=np.int64)
    if profile!="ordered":
        delay=rng.integers(0,61,size=len(t))
        if PROFILE[profile]:
            delay+=7200*(rng.random(len(t))<PROFILE[profile])
    order=np.argsort(t+delay,kind="stable")
    return list(zip(t[order].tolist(),v[order].tolist(),delay[order].tolist()))

class TimestampPrefix:
    """Independent oracle: keep all arrivals; query the complement of prefix ≤ cutoff."""
    def __init__(self,events):
        self.keys=sorted({t for t,v,_ in events})
        self.idx={t:i+1 for i,t in enumerate(self.keys)}
        self.count=[0]*(len(self.keys)+1)
        self.fares=[0]*(len(self.keys)+1)
        self.n=0;self.total=0
    def point(self,t,v):
        self.n+=1;self.total+=v
        i=self.idx[t]
        while i<len(self.count):
            self.count[i]+=1;self.fares[i]+=v
            i+=i&-i
    def outside(self,cutoff):
        i=bisect.bisect_right(self.keys,cutoff)
        n=s=0
        while i:
            n+=self.count[i];s+=self.fares[i]
            i-=i&-i
        return self.n-n,self.total-s

def replay(profile,seed,period):
    d=load_replay(profile,seed)
    ref=TimestampPrefix(d)
    a,b=[cls(ExactFare,period=dt.timedelta(seconds=period)) for cls in (Stock,Guarded)]
    err=wrong_mean=over_dollar=stale=stale_equal=0
    worst=0.; first=None
    hi=None
    nmax=0
    for i,(t,v,lag) in enumerate(d,1):
        old=hi
        if hi is not None and t<=hi-period:
            stale+=1
            stale_equal+=int(t==hi-period)
        hi=t if hi is None else max(hi,t)
        clock=when(t)
        ref.point(t,v)
        n,s=ref.outside(hi-period)
        nmax=max(nmax,n)
        a.update(v,t=clock)
        b.update(v,t=clock)
        ao=(a.obj.n,a.obj.cents); bo=(b.obj.n,b.obj.cents)
        assert bo==(n,s),(profile,i,t,bo,n,s)
        if i<=256:
            exact=[u for d0,u,_ in d[:i] if hi-period<d0<=hi]
            assert (len(exact),sum(exact))==(n,s)
        if ao!=(n,s):
            err+=1
            delta=abs(ao[1]*n-ao[0]*s)
            scale=100*n*ao[0]
            off=delta/scale
            wrong_mean+=int(delta!=0)
            over_dollar+=int(delta>=scale)
            worst=max(worst,off)
            if first is None:
                first=dict(step=i,event=clock.isoformat(),max_previous=when(old).isoformat(),
                           delay=lag,value_cents=v,stock_count=ao[0],exact_count=n,
                           stock_mean_dollars=a.get()/100,correct_mean_dollars=s/n/100)
    return dict(profile=profile,seed=seed,window_seconds=period,total=len(d),stale=stale,stale_left_edge=stale_equal,
        wrong_stock_state=err,wrong_stock_mean=wrong_mean,mean_off_by_at_least_one_dollar=over_dollar,
        max_mean_error_dollars=worst,max_live=nmax,wrong_guard_state=0,first_stock_error=first)

def main():
    a=argparse.ArgumentParser();a.add_argument("job",choices=["prepare","controls","audit","diff"]);q=a.parse_args()
    if q.job=="prepare":print(json.dumps(prepare(),indent=2))
    elif q.job=="controls":print(json.dumps(controls(),indent=2))
    elif q.job=="diff":print("".join(difflib.unified_diff(stock_source.splitlines(True),patch_source.splitlines(True),
                            fromfile="River 0.27.0 TimeRolling.update (dedented)",tofile="correctness guard")),end="")
    else:
        for period in PERIODS:
            for name in PROFILE:
                for seed in ((815,) if name in ("ordered","jitter_60s") else (815,927,1087)):
                    print(json.dumps(replay(name,seed,period)),flush=True)
if __name__=="__main__": main()
