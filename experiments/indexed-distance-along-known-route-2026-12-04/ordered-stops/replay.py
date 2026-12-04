import csv, ctypes as C, io, itertools, json, math, statistics, time, zipfile
from collections import defaultdict
from array import array

lib=C.CDLL('./audit.so')
p=C.POINTER(C.c_double)
lib.place.argtypes=[p,p,C.c_long,p,p,C.c_long,p,C.c_int]
lib.place.restype=C.c_int
def arr(x): return (C.c_double * len(x))(*x)
with zipfile.ZipFile('trimet.zip') as z:
    def rows(name):
        with z.open(name+'.txt') as f:
            yield from csv.DictReader(io.TextIOWrapper(f,encoding='utf-8-sig'))
    stops={r['stop_id']:(float(r['stop_lat']),float(r['stop_lon'])) for r in rows('stops')}
    trips={r['trip_id']:r['shape_id'] for r in rows('trips')}
    shapes=defaultdict(list)
    for r in rows('shapes'):
        if r['shape_dist_traveled']:
            shapes[r['shape_id']].append((int(r['shape_pt_sequence']),float(r['shape_pt_lat']),float(r['shape_pt_lon']),float(r['shape_dist_traveled'])))
    times=defaultdict(list)
    bad=set()
    for r in rows('stop_times'):
        if not r['shape_dist_traveled']: bad.add(r['trip_id']); continue
        times[r['trip_id']].append((int(r['stop_sequence']),r['stop_id'],float(r['shape_dist_traveled'])))
shape_data={}
for k, v in shapes.items():
    if len(v)<2: continue
    v.sort()
    _, a,b,c=zip(*v)
    if c[-1] <= 0: continue
    shape_data[k]=(arr(a),arr(b),c)
patterns={}
inconsistent=set()
for t,v in sorted(times.items()):
    shape=trips.get(t)
    if t in bad or shape not in shape_data or len(v)<2: continue
    _, ids, dist=zip(*sorted(v))
    k=shape,ids
    if k in patterns and patterns[k][0]!=dist: inconsistent.add(k)
    else: patterns[k]=(dist,t)
def ground(a,b,dc):
    def hav(x,y):
        rad=math.radians
        d=math.sin(rad(y[0]-x[0])/2)**2+math.cos(rad(x[0]))*math.cos(rad(y[0]))*math.sin(rad(y[1]-x[1])/2)**2
        return 6371010*2*math.asin(math.sqrt(d))
    pos=[0.]
    for x,y in itertools.pairwise(zip(a,b)): pos.append(pos[-1]+hav(x,y))
    from bisect import bisect_right
    def get(d):
        j=max(0,min(len(dc)-2,bisect_right(dc,d)-1))
        f=(d-dc[j])/(dc[j+1]-dc[j]) if dc[j+1]>dc[j] else 0
        return pos[j]+max(0,min(1,f))*(pos[j+1]-pos[j])
    return get, pos[-1]
cases=[]
excluded=0
for (shape,ids),(d,t) in patterns.items():
    if (shape,ids) in inconsistent: continue
    a,b,dc=shape_data[shape]
    if any(x>y for x,y in itertools.pairwise(dc)) or any(x>y for x,y in itertools.pairwise(d)) or min(d)<dc[0] or max(d)>dc[-1]:
        excluded+=1; continue
    get,total=ground(a,b,dc)
    sa,sb=map(arr,zip(*(stops[i] for i in ids)))
    cases.append((a,b,sa,sb,arr([0]*len(sa)),tuple(map(get,d)),ids,shape,t,total))
def call(case,mode):
    a,b,sa,sb,out,*_=case
    return lib.place(a,b,len(a),sa,sb,len(sa),out,mode)
stats=defaultdict(int)
err=[[],[]]
for case in cases:
    *_,out,truth,ids,shape,trip,total=case
    loop=ids[0]==ids[-1]
    stats['n']+=1; stats['stops']+=len(ids); stats['loop']+=loop
    code=call(case,0); stock=tuple(out)
    stats['upstream_full']+=code==0
    code=call(case,1); fast=tuple(out)
    stats['fast']+=code==-1
    stats['fast_loop']+=code==-1 and loop
    stats['not_identical']+=bytes(array('d',fast))!=bytes(array('d',stock))
    call(case,3); stats['prune_vs_full']+=tuple(out)!=stock
    call(case,2); naive=tuple(out)
    rev=any(y+1e-8<x for x,y in itertools.pairwise(naive))
    stats['naive_reversals']+=rev
    stats['naive_reversals_loops']+=rev and loop
    stats['ordered_reversals']+=any(y+1e-8<x for x,y in itertools.pairwise(stock))
    e=[tuple(abs(g-r) for g,r in zip(ans,truth)) for ans in (naive,stock)]
    for i in range(2):
        err[i].extend(e[i])
        stats['>100m_'+str(i)] += sum(x>100 for x in e[i])
        stats['>100m_last_loop_'+str(i)] += loop and e[i][-1]>100
    if loop and e[0][-1]>1000 and e[1][-1]<20 and 'example' not in stats:
        stats['example']=[shape,trip,ids[0],naive[-1],stock[-1],truth[-1],total]
for mode in [0,1,1,0,0,1,1,0,0,1]:
    start=time.perf_counter()
    for case in cases: call(case,mode)
    print('cold native',mode,(time.perf_counter()-start)*1000,flush=True)
print(json.dumps(dict(stats),indent=2))
print('P95, MAE (m)',[(sorted(es)[round((len(es)-1)*.95)],statistics.mean(es)) for es in err])
print('excluded',excluded,len(inconsistent))
