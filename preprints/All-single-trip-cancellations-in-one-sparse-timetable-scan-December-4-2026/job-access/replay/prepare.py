import csv
import datetime
import io
from pathlib import Path
from collections import defaultdict
import zipfile
f=zipfile.ZipFile("mbta.zip")
def rows(name):
    with f.open(name+".txt") as p:
        yield from csv.DictReader(io.TextIOWrapper(p,encoding="utf-8-sig"))
def date(s): return datetime.date.fromisoformat(f"{s[:4]}-{s[4:6]}-{s[6:]}")
def time(s):
    h,m,t=map(int,s.split(":"));return h*3600+60*m+t
dates=["20261201","20261128"]
active={}
for d in dates:
    weekday=date(d).strftime("%A").lower()
    use={r["service_id"] for r in rows("calendar") if r["start_date"]<=d<=r["end_date"] and r[weekday]=="1"}
    for r in rows("calendar_dates"):
        if r["date"]==d:
            if r["exception_type"]=="1":use.add(r["service_id"])
            elif r["exception_type"]=="2":use.discard(r["service_id"])
    active[d]=use
routes={r["route_id"] for r in rows("routes") if r["route_type"] in {"0","1","2","3","4"}}
trips={r["trip_id"]:r["service_id"] for r in rows("trips") if r["route_id"] in routes and any(r["service_id"] in a for a in active.values())}
parents={r["stop_id"]:(r["parent_station"] or r["stop_id"]) for r in rows("stops")}
seq=defaultdict(list)
for r in rows("stop_times"):
    t=r["trip_id"]
    if t in trips:
        seq[t].append((int(r["stop_sequence"]),time(r["arrival_time"]),time(r["departure_time"]),
                       parents[r["stop_id"]],r["pickup_type"] in ("","0"),r["drop_off_type"] in ("","0")))
for d in dates:
    stops=sorted({u[3] for t,ls in seq.items() if trips[t] in active[d] for u in ls})
    stop={s:i for i,s in enumerate(stops)}
    used=sorted(t for t,ls in seq.items() if trips[t] in active[d] and len(ls)>=2)
    edges=[]; zero=0
    for k,t in enumerate(used):
        ls=sorted(seq[t])
        for a,b in zip(ls,ls[1:]):
            assert a[1]<=a[2]<=b[1]<=b[2], (t,a,b)
            zero+=int(a[2]==b[1])
            edges.append((a[2],k,a[0],b[1],stop[a[3]],stop[b[3]],int(a[4]),int(b[5])))
    edges.sort()
    queries=[(stop[s],time(t),7200,120) for t in ("07:30:00","17:00:00")
             for s in ("place-sstat","place-harsq","place-forhl","place-wondl")]
    with open(f"mbta-{d}.txt","w") as out:
        print(len(stops),len(used),len(edges),len(queries),file=out)
        for dep,k,_,arr,src,dst,b,a in edges: print(src,dst,k,dep,arr,b,a,file=out)
        for q in queries: print(*q,file=out)
    Path(f"stops-{d}.txt").write_text("\n".join(stops)+"\n")
    print(d,"trips",len(used),"connections",len(edges),"stops",len(stops),"zero-duration",zero)

