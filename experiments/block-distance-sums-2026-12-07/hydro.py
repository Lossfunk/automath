import collections
import ctypes as C
import hashlib
import io
import json
import numpy as np
import shapefile
import zipfile
from replay import arr, bench, run, timed, wd

native=C.CDLL(str(wd/'tree.so'))
native.forest.argtypes=[C.c_int,C.c_int,arr(np.int32),arr(np.int64),arr(np.int32)]
native.forest.restype=C.c_int

def ref(n,e):
    e=np.ascontiguousarray(e,dtype=np.int32)
    a=np.empty(n,dtype=np.int64);r=np.empty(n,dtype=np.int32)
    rc=native.forest(n,len(e),e,a,r)
    if rc:raise ValueError(rc)
    return a,r

def dataset():
    with zipfile.ZipFile(wd/'HydroRIVERS_v10_au_shp.zip') as z:
        stem='HydroRIVERS_v10_au_shp/HydroRIVERS_v10_au.dbf'
        with io.BytesIO(z.read(stem)) as dbf:
            shp=shapefile.Reader(dbf=dbf)
            fields=['HYRIV_ID','NEXT_DOWN','LENGTH_KM','MAIN_RIV']
            # DBF iteration keeps its own field order.
            table=[tuple(r.as_dict()[f] for f in fields) for r in shp.iterRecords(fields=fields)]
    counts=collections.Counter(main for _,_,_,main in table)
    basin=max(counts,key=lambda i:(counts[i],-i))
    t=sorted((i,p,round(w*100)) for i,p,w,b in table if b==basin)
    pos={i:k for k,(i,_,_) in enumerate(t)}
    lens={i:w for i,_,w in t}
    e=[(pos[i],pos[p],w+lens[p]) for i,p,w in t if p in pos and p!=i]
    assert all(w>0 for i,j,w in e)
    return basin,len(table),[i for i,_,w in t],np.asarray(e,dtype=np.int32)

def cut(n,e,k):
    a=[[] for _ in range(n)]
    for i,j,w in e:
        a[i].append(int(j));a[j].append(int(i))
    q=[0];v={0:0}
    for u in q:
        if len(q)==k:break
        for j in sorted(a[u]):
            if j not in v:
                v[j]=len(q);q.append(j)
                if len(q)==k:break
    return len(q),[(v[i],v[j],w) for i,j,w in e if i in v and j in v]

if __name__=='__main__':
    basin,original,ids,e=dataset()
    print('HydroRIVERS records',original,'largest MAIN_RIV',basin,'nodes',len(ids),'edges',len(e),flush=True)
    cn,ce=cut(len(ids),e,6000)
    bench('HydroRIVERS largest basin, 6000-reach connected subset, units 5m',cn,ce,rep=3)
    t,(a,r,s)=timed(lambda:run(2,len(ids),e),5)
    u,(b,p)=timed(lambda:ref(len(ids),e),5)
    np.testing.assert_array_equal(a,b);np.testing.assert_array_equal(r,p)
    best=int(np.argmin(np.where(r==r.max(),a,np.iinfo(np.int64).max)))
    outlet=ids.index(basin)
    reach_average=lambda k: int(a[k])*0.005/(int(r[k])-1)
    print(json.dumps(dict(dataset='HydroRIVERS largest basin all reaches',basin=basin,vertices=len(ids),edges=len(e),
                         medians_ms={'blocks+sweep':t,'tree_reroot':u},stats=list(map(int,s)),max_reach=int(r.max()),
                         reach_id_with_min_total_length=ids[best],farness_in_5m_units=int(a[best]),
                         outlet_reach_id=ids[outlet],mean_km_center=reach_average(best),mean_km_outlet=reach_average(outlet),
                         sum_sha256=hashlib.sha256(a.astype('<i8').tobytes()).hexdigest())),flush=True)
