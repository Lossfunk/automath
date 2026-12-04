"""Deterministic Boston walking preprocessing for the matched replay."""
import csv
from collections import defaultdict
import gzip
import io
import math
from pathlib import Path
from zipfile import ZipFile
from time import perf_counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import cKDTree
import osmium
import shapefile

speed=1.33
cutoff=2700
max_leg=900
out=Path(".")
core=(42.23,42.46,-71.27,-70.96)  # model's employment catchment, not entire MPO
graph_bounds=(42.17,42.52,-71.34,-70.88)
sy=111195.0
sx=sy*math.cos(math.radians(42.35))
def in_box(la,lo,b):
    return b[0]<=la<=b[1] and b[2]<=lo<=b[3]
def xy(la,lo):return (lo+71.1)*sx,(la-42.35)*sy
unwalkable={"motorway","motorway_link","trunk","trunk_link","construction","proposed","raceway","bus_guideway","cycleway","corridor"}
class Graph(osmium.SimpleHandler):
    def __init__(self):
        super().__init__()
        self.idx={};self.points=[];self.arc={}
    def put(self,n):
        j=self.idx.get(n.ref)
        if j is None:
            j=len(self.points);self.idx[n.ref]=j;self.points.append(xy(n.lat,n.lon))
        return j
    def edge(self,i,j,w):
        self.arc[i,j]=min(w,self.arc.get((i,j),1000000))
    def way(self,w):
        ts=w.tags
        hw=ts.get("highway")
        if not hw or hw in {"construction","proposed","raceway"}:return
        foot=ts.get("foot")
        good=foot in {"yes","designated","permissive","official"}
        if foot in {"no","private","customers"}:return
        if not good and (hw in unwalkable or ts.get("access") in {"no","private","customers"}):return
        one=ts.get("oneway:foot")
        a=None
        for n in w.nodes:
            if not n.location.valid() or not in_box(n.lat,n.lon,graph_bounds):
                a=None;continue
            b=self.put(n)
            if a is not None and a!=b:
                x,y=self.points[a];u,v=self.points[b]
                d=max(1,math.ceil(math.hypot(x-u,y-v)/speed))
                if one!="-1":self.edge(a,b,d)
                if one not in {"yes","1","true"}:self.edge(b,a,d)
            a=b

def road():
    g=Graph()
    g.apply_file("ma.osm.pbf",locations=True)
    n=len(g.points)
    print("pedestrian vertices",n,"directed arcs",len(g.arc),flush=True)
    i=np.fromiter((p[0] for p in g.arc),dtype=np.int32)
    j=np.fromiter((p[1] for p in g.arc),dtype=np.int32)
    k=np.fromiter(g.arc.values(),dtype=np.int32)
    return np.asarray(g.points),coo_matrix((k,(i,j)),shape=(n,n)).tocsr()

def data_sources():
    with gzip.open("jobs.csv.gz","rt",encoding="utf-8") as f:
        jobs={j["w_geocode"]:int(j["C000"]) for j in csv.DictReader(f) if int(j["C000"])>0}
    z=ZipFile("blocks.zip")
    u=next(n for n in z.namelist() if n.endswith(".dbf"))
    sh=shapefile.Reader(dbf=io.BytesIO(z.read(u)),encoding="latin1")
    selected=[]
    for k in sh.iterRecords(fields=["GEOID20","INTPTLAT20","INTPTLON20"]):
        if k[0] in jobs and in_box(float(k[1]),float(k[2]),core):
            selected.append((k[0],jobs[k[0]],*xy(float(k[1]),float(k[2]))))
    with ZipFile("mbta.zip") as z:
        with z.open("stops.txt") as f:
            stop={}
            for s in csv.DictReader(io.TextIOWrapper(f,encoding="utf-8-sig")):
                if s["stop_lat"] and s["stop_lon"]:
                    stop[s["stop_id"]]=(float(s["stop_lat"]),float(s["stop_lon"]))
    return selected,stop

def main():
    p,g=road()
    jobs,stop=data_sources()
    D="20261201"
    stops=Path(f"stops-{D}.txt").read_text().splitlines()
    print("positive-weight employment blocks in catchment",len(jobs),flush=True)
    tree=cKDTree(p)
    sj,ij=tree.query(np.asarray([(x,y) for _,_,x,y in jobs]))
    sj=np.ceil(sj/speed).astype(np.int32)
    stop_points=np.asarray([xy(*stop.get(s,(0,0))) for s in stops])
    ss,is_=tree.query(stop_points)
    valid=np.fromiter((in_box(*stop.get(s,(0,0)),graph_bounds) for s in stops),dtype=bool)
    valid&=(ss<=200)
    sc=np.ceil(ss/speed).astype(np.int32)
    jobgood=sj*speed<=200
    snapped=np.flatnonzero(jobgood)
    print("employment blocks snapped",len(snapped),"of",len(jobs),"eligible stops",int(valid.sum()),flush=True)
    departures=tuple(7*3600+300*i for i in range(12))
    origins=["place-sstat","place-harsq","place-forhl","place-wondl"]
    read_stop={sid:i for i,sid in enumerate(stops)}
    upstream=[]; direct=[]
    for sid in origins:
        i=read_stop[sid]
        assert valid[i]
        a=dijkstra(g,indices=int(is_[i]),directed=True,limit=cutoff)
        w=a[is_]+sc[i]+sc
        upstream.append([(int(k),int(w[k])) for k in np.where(valid & (w<=max_leg))[0]])
        walk=a[ij]+sc[i]+sj
        direct.append(jobgood & (walk<cutoff))
    egress=[[] for _ in jobs]
    both=g.T.tocsr()
    # Compute block->stop on the reverse graph, equivalent to stop->block on g.
    stopids=np.flatnonzero(valid)
    uniq,inv=np.unique(ij[snapped],return_inverse=True)
    batches={}
    for b,i in zip(snapped,inv):
        batches.setdefault(int(i),[]).append(int(b))
    for at in range(0,len(uniq),24):
        ix=uniq[at:at+24]
        mat=dijkstra(both,indices=ix,directed=True,limit=max_leg)
        for ixid,d0 in enumerate(mat,at):
            costs=d0[is_[stopids]]+sc[stopids]
            poss=np.flatnonzero(costs<=max_leg)
            for block in batches[ixid]:
                u=sj[block]
                egress[block]=[(int(stopids[i]),int(costs[i]+u)) for i in poss if costs[i]+u<=max_leg]
    nlink=sum(map(len,egress))
    bmass=sum(w for i,(_,w,_,_) in enumerate(jobs) if egress[i] or any(d[i] for d in direct))
    print("egress links",nlink,"jobs on linked or walked blocks",bmass, flush=True)
    with open("walk.txt","w") as f:
        print(len(jobs),len(origins),len(departures),file=f)
        print(*departures,file=f)
        for o,sid in enumerate(origins):
            print(sid,len(upstream[o]),file=f)
            for stop,sec in upstream[o]:print(stop,sec,file=f)
        for i,((geoid,wt,_,_),eg) in enumerate(zip(jobs,egress)):
            print(geoid,wt,sum(1<<j for j,d in enumerate(direct) if d[i]),len(eg),file=f)
            for u,t in eg:print(u,t,file=f)
if __name__=="__main__":
    start=perf_counter()
    main()
    print("shared walking preparation seconds",perf_counter()-start)
