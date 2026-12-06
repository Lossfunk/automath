import hashlib,json,gc,time,sys
from pathlib import Path
import numpy as np
import shapely as S
from shapely.geometry import shape
from shapely.strtree import STRtree
from rasterio.features import rasterize
from rasterio.transform import from_origin
from exactextract import exact_extract
from exactextract.feature import JSONFeatureSource
from exactextract.raster import NumPyRasterSource

src=next((Path(x) for x in sys.argv[1:] if not x.startswith('--')),Path('wfs.geojson'))
assert hashlib.sha256(src.read_bytes()).hexdigest()=='ca69fba7b0b47a541ad8fe47ecf314af02b58de9408dd4036f8194a476795fcd'
D=json.loads(src.read_bytes())
features=D['features']
assert len(features)==154 and all(f['properties']['jaar']==2025 for f in features)
tagged=[dict(f,properties={'ordinal':i+1}) for i,f in enumerate(features)]
geoms=np.array([shape(f['geometry']) for f in features])
assert S.is_valid(geoms).all()
n=len(geoms)
eps=1e-8

def exact(x,y,w,h,d):
    src=NumPyRasterSource(np.ones((h,w), np.uint8),x,y,x+w*d,y+h*d)
    records=exact_extract(src,JSONFeatureSource(tagged),['cell_id','coverage'],include_cols=['ordinal'])
    maxarea=np.zeros(w*h,dtype=np.float64)
    packed=[]
    for r in records:
        p=r['properties']
        cells=np.asarray(p['cell_id'],dtype=np.intp)
        area=np.asarray(p['coverage'],dtype=np.float64)
        maxarea[cells]=np.maximum(maxarea[cells],area)
        packed.append((p['ordinal'],cells,area))
    winner=np.zeros(w*h,dtype=np.int32)
    for j,c,a in sorted(packed,key=lambda row:row[0],reverse=True):
        c=c[(a>eps)&(a>=maxarea[c]-eps)]
        winner[c]=j
    return winner

def center(x,y,w,h,d):
    opts=dict(out_shape=(h,w),transform=from_origin(x,y+h*d,d,d))
    return rasterize(list(zip(geoms[::-1],range(n,0,-1))),dtype='int32',**opts).ravel()

def hybrid(x,y,w,h,d):
    opts=dict(out_shape=(h,w),transform=from_origin(x,y+h*d,d,d))
    out= center(x,y,w,h,d)
    boundary=rasterize([(g,1) for g in S.boundary(geoms)],all_touched=True,**opts)
    ids=np.flatnonzero(boundary)
    row,col=np.divmod(ids,w)
    xx=x+d*col
    yy=y+d*(h-1-row)
    cells=S.box(xx,yy,xx+d,yy+d)
    ii,j=STRtree(geoms).query(cells)
    areas=S.area(S.intersection(cells[ii],geoms[j]))/(d*d)
    top=np.zeros(len(ids),dtype=np.float64)
    np.maximum.at(top,ii,areas)
    q=(areas>eps)&(areas>=top[ii]-eps)
    best=np.full(len(ids),n+1,dtype=np.int32)
    np.minimum.at(best,ii[q],1+j[q])
    out[ids]=np.where(best<=n,best,0)
    return out,len(ids)

def sample(x,y,w,h,d,k):
    # Burn fine-point labels then take modal non-background label. A bin-count
    # encoding avoids testing each parcel against every fine sample.
    fine=center(x,y,w*k,h*k,d/k).reshape(h,k,w,k).transpose(0,2,1,3).reshape(-1,k*k)
    r,c=np.nonzero(fine)
    pairs,cts=np.unique(r.astype(np.int64)*(n+1)+fine[r,c],return_counts=True)
    r,c=np.divmod(pairs,n+1)
    mode=np.zeros(w*h,dtype=np.int32)
    np.maximum.at(mode,r,cts)
    best=np.full(w*h,n+1,dtype=np.int32)
    g=cts==mode[r]
    np.minimum.at(best,r[g],c[g])
    return np.where(best<=n,best,0)

def verify(x,y,w,h,d,ref):
    # Independent check including random nonempty and empty nominal pixels.
    rng=np.random.default_rng(34876)
    ids=np.r_[rng.choice(w*h,200,replace=False),
              rng.choice(np.flatnonzero(ref),100,replace=False)]
    rr,cc=np.divmod(ids,w)
    xx=x+d*cc; yy=y+d*(h-1-rr)
    cells=S.box(xx,yy,xx+d,yy+d)
    ii,j=STRtree(geoms).query(cells)
    area=S.area(S.intersection(geoms[j],cells[ii]))/(d*d)
    for i,label in enumerate(ref[ids]):
        q=ii==i
        a=area[q]
        if len(a)==0 or a.max()<=eps:
            assert label==0
        else:
            assert label==1+np.min(j[q][(a>eps)&(a>=a.max()-eps)])
    return len(ids)

classes=np.array([0,*[f['properties']['gewascode'] for f in features]])
if __name__ == "__main__":
    for x,y,w,h,d in [(174000,487000,250,300,10),(174005,487005,249,299,10),(174000,487000,500,600,5),(174000,487000,125,150,20)]:
        methods=[exact,center,*[lambda *a,k=k:sample(*a,k) for k in (2,4,8)]]
        outputs=[None]*len(methods)
        times=[[] for _ in methods]
        for k in range(7):
            gc.collect()
            for i in np.random.default_rng(44+k).permutation(len(methods)):
                t=time.perf_counter()
                outputs[i]=methods[i](x,y,w,h,d)
                times[i].append((time.perf_counter()-t)*1000)
        ref=outputs[0]
        print('GRID',x,y,d,'pixels',w*h,'covered',np.count_nonzero(ref),'GEOS checked',verify(x,y,w,h,d,ref),flush=True)
        for i,(name,out,tms) in enumerate(zip(['exactextract','center','2x','4x','8x'],outputs,times)):
            neq=ref!=out
            wrongclass=classes[ref]!=classes[out]
            print(name,'median ms',round(float(np.median(tms)),2),'parcel diff',int(neq.sum()),
                  'class diff',int(wrongclass.sum()),'class diff both occupied',int((wrongclass&(out>0)&(ref>0)).sum()),flush=True)
        hybrid_times=[]
        for j in range(3):
            start=time.perf_counter()
            out,b=hybrid(x,y,w,h,d)
            hybrid_times.append((time.perf_counter()-start)*1000)
            assert np.array_equal(out,ref)
        print('boundary cells',b,'median ms',round(float(np.median(hybrid_times)),2),'disagreements',0,flush=True)
    if '--write-tif' in sys.argv:
        import rasterio
        winner=exact(174000,487000,250,300,10)
        with rasterio.open('largest-parcel-crop-10m.tif','w',driver='GTiff',
                           width=250,height=300,count=1,dtype='int32',nodata=0,
                           crs='EPSG:28992',transform=from_origin(174000,490000,10,10),
                           compress='deflate') as dst:
            dst.write(classes[winner].astype('int32').reshape(300,250),1)
