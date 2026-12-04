"""One scheduled stop sequence per GTFS shape; not recorded vehicle positions."""
from collections import defaultdict
from csv import DictReader
from io import TextIOWrapper
import zipfile
import numpy as np
from pyproj import Transformer
import shapely as sh
from replay import Native,ShapelyIndex,compilelib,ms

def corpus():
    transformer=Transformer.from_crs(4326,32619,always_xy=True)
    def xy(points):
        z=np.asarray(points,dtype=float)
        return np.ascontiguousarray(np.column_stack(transformer.transform(z[:,0],z[:,1])))
    with zipfile.ZipFile("MBTA_GTFS.zip") as f:
        def rows(n):
            return DictReader(TextIOWrapper(f.open(n),encoding='utf-8-sig'))
        keep={}
        for r in rows('trips.txt'):
            shape,trip=r['shape_id'],r['trip_id']
            if shape and (shape not in keep or trip<keep[shape]):
                keep[shape]=trip
        inverse={trip:shape for shape,trip in keep.items()}
        stop_coord={r['stop_id']:(float(r['stop_lon']),float(r['stop_lat']))
                    for r in rows('stops.txt') if r['stop_lon'] and r['stop_lat']}
        shape_coord=defaultdict(list)
        for r in rows('shapes.txt'):
            shape=r['shape_id']
            if shape in keep:
                shape_coord[shape].append((int(r['shape_pt_sequence']),float(r['shape_pt_lon']),float(r['shape_pt_lat'])))
        stop_by_shape=defaultdict(list)
        for r in rows('stop_times.txt'):
            k=r['trip_id']
            if k in inverse and r['stop_id'] in stop_coord:
                stop_by_shape[inverse[k]].append((int(r['stop_sequence']),*stop_coord[r['stop_id']]))
    return [(s,xy([r[1:] for r in sorted(points)]),xy([r[1:] for r in sorted(stop_by_shape[s])]))
            for s,points in sorted(shape_coord.items()) if len(points)>=2 and stop_by_shape[s]]

def main():
    nat=compilelib()
    rows=corpus()
    count=sum(len(q) for s,v,q in rows)
    print('shapes',len(rows),'stops',count,'segments',sum(len(v)-1 for s,v,q in rows),flush=True)
    exact_stock_index=exact_stock_native=outlier_index=outlier_native=0
    max_index=max_native=0.
    cache=[]
    for name,v,q in rows:
        line=sh.LineString(v)
        pts=sh.points(q)
        idx=ShapelyIndex(v)
        si=Native(nat,v,False)
        ni=Native(nat,v,True)
        stock=sh.line_locate_point(line,pts)
        op,oi=idx.query(pts)
        dense,sd=si.query(q,0)
        indexed,nd=ni.query(q,1)
        np.testing.assert_array_equal(sd,nd)
        np.testing.assert_array_equal(dense,indexed)
        for x,native in [(op,False),(indexed,True)]:
            exact=int(np.count_nonzero(x.view(np.uint64)==stock.view(np.uint64)))
            errors=np.abs(stock-x)
            magnitude=float(np.max(errors))
            n=int(np.count_nonzero(errors>1e-7))
            if native:
                exact_stock_native+=exact;outlier_native+=n;max_native=max(max_native,magnitude)
            else:
                exact_stock_index+=exact;outlier_index+=n;max_index=max(max_index,magnitude)
            if n:
                print("case",name,"native" if native else "shapely","outliers",n,"max_m",magnitude,flush=True)
        cache.append((line,pts,idx,si,ni,q))
    print('agreement',dict(shapely_exact=exact_stock_index,native_exact=exact_stock_native,
                           shapely_outliers=outlier_index,native_outliers=outlier_native,
                           max_shapely_m=max_index,max_native_m=max_native),flush=True)

    def cold(m):
        for _,v,q in rows:
            if m==0: sh.line_locate_point(sh.LineString(v),sh.points(q))
            elif m==1: ShapelyIndex(v).query(sh.points(q))
            else:
                j=m-2
                i=Native(nat,v,bool(j))
                try: i.query(q,j)
                finally:i.close()
    funcs=[lambda:[sh.line_locate_point(l,p) for l,p,idx,si,ni,q in cache],
           lambda:[idx.query(p) for l,p,idx,si,ni,q in cache],
           lambda:[si.query(q,0) for l,p,idx,si,ni,q in cache],
           lambda:[ni.query(q,1) for l,p,idx,si,ni,q in cache]]
    print('gtfs_times_ms',dict(zip(('stock','shapely_tree','native_scan','native_tree'),
        [dict(warm=ms(f,3),cold=ms(lambda:cold(i),3)) for i,f in enumerate(funcs)])),flush=True)
    for l,p,idx,si,ni,q in cache:
        si.close();ni.close()
if __name__=='__main__': main()
