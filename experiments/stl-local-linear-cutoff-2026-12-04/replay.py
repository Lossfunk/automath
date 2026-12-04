"""One-pass audit; guard-only intervention, not a forecasting accuracy test."""
import argparse, hashlib, json, time, zipfile
from pathlib import Path
import numpy as np
import pandas as pd
from statsmodels.tsa.seasonal import STL
from diagnostic import STL as Trace

def read(path):
    with zipfile.ZipFile(path) as z, z.open("household_power_consumption.txt") as f:
        df = pd.read_csv(f, sep=";", usecols=["Date", "Time", "Global_active_power"],
                         na_values=["?"], dtype={"Global_active_power":"float64"})
    t = pd.to_datetime(df.Date+" "+df.Time,format="%d/%m/%Y %H:%M:%S")
    assert (t.diff().iloc[1:] == pd.Timedelta(minutes=1)).all()
    raw = df.Global_active_power
    return raw.interpolate(limit_direction="both").to_numpy(), int(raw.isna().sum()), str(t.iloc[0]), str(t.iloc[-1])

def run(y, mode, jump, period=1440):
    opts = dict(period=period, trend_jump=jump,low_pass_jump=jump)
    if mode=="mean": opts.update(trend_deg=0,low_pass_deg=0)
    a = (Trace if mode in ("trace","local") else STL)(y, **opts)
    if mode=="local": a.local_guard = True
    start = time.monotonic()
    result = a.fit(inner_iter=1,outer_iter=0)
    details = dict(seconds=time.monotonic()-start, config=a.config)
    if mode in ("trace","local"): details.update(lines=a.full_lines,means=a.full_means)
    return result, details

p=argparse.ArgumentParser()
p.add_argument("--data",default="power.zip")
p.add_argument("--jump",type=int,default=1)
p.add_argument("mode",choices=["trace","local","stock","mean","control","report"])
args=p.parse_args()
if args.mode == "control":
    short = np.arange(1.,4.)
    long = np.arange(1.,2002.)
    st=Trace(short,period=2)
    assert abs(st.probe(short,3)-1)<1e-15
    v=st.probe(long,3)
    assert abs(v-(1+343/855))<1e-15
    rng=np.random.default_rng(880)
    y=rng.normal(size=10000)
    a, _ = run(y,"stock",1,144)
    b, d = run(y,"trace",1,144)
    assert d["lines"] > 0
    print(json.dumps(dict(short=1.,long=v, maxabs=float(np.max(np.abs(a.trend-b.trend))),trace=d)))
elif args.mode!="report":
    y, missing, start, end = read(args.data)
    r, d = run(y,args.mode,args.jump)
    d.update(n=len(y),missing=missing,start=start,end=end,dataset_sha256=hashlib.sha256(Path(args.data).read_bytes()).hexdigest())
    np.savez(f"{args.mode}-{args.jump}.npz",trend=r.trend,seasonal=r.seasonal)
    print(json.dumps(d))
else:
    a=np.load(f"stock-{args.jump}.npz")
    for mode in ("trace","mean","local"):
        b=np.load(f"{mode}-{args.jump}.npz")
        for c in ("trend","seasonal"):
            diff=np.abs(a[c]-b[c]); interior=diff[10*1440:-10*1440]
            print(mode,c,"bitwise",bool(np.array_equal(a[c].view(np.uint64),b[c].view(np.uint64))),
                  "mean",float(diff.mean()),"p99",float(np.quantile(diff,.99)),"max",float(diff.max()),
                  "interiorMax",float(interior.max()),"max_at",int(diff.argmax()))
