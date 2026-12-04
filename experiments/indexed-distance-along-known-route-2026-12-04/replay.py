"""Compare route chainages, not physical location or map-matching accuracy."""
import ctypes as c
from fractions import Fraction
from pathlib import Path
from random import Random
from statistics import median
from subprocess import run
from time import perf_counter_ns
import json
import numpy as np
import shapely as sh
from data import load

def compilelib():
    run(['g++','-O3','-march=native','-ffp-contract=off','-std=c++17','-shared','-fPIC',
         'native.cpp','-o','native.so'],check=True)
    lib=c.CDLL(str(Path('native.so').resolve()))
    dbl=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
    i32=np.ctypeslib.ndpointer(dtype=np.int32,flags='C_CONTIGUOUS')
    lib.make_line.argtypes=[dbl,c.c_int,c.c_int]
    lib.make_line.restype=c.c_void_p
    lib.dispose_line.argtypes=[c.c_void_p]
    lib.query_line.argtypes=[c.c_void_p,dbl,c.c_int,c.c_int,dbl,i32]
    return lib
class Native:
    def __init__(self,lib,v,build):
        self.lib=lib
        self.ptr=lib.make_line(v,len(v),int(build))
        if self.ptr is None: raise ValueError('route needs at least two vertices')
    def query(self,q,method):
        result=np.empty(len(q),dtype=np.float64)
        ids=np.empty(len(q),dtype=np.int32)
        self.lib.query_line(self.ptr,q,len(q),method,result,ids)
        return result,ids
    def close(self): self.lib.dispose_line(self.ptr)
class ShapelyIndex:
    def __init__(self,v):
        self.segments=sh.linestrings(np.stack((v[:-1],v[1:]),axis=1))
        self.prefix=np.r_[0.,np.cumsum(sh.length(self.segments))]
        self.tree=sh.STRtree(self.segments)
    def query(self,pts):
        pairs=self.tree.query_nearest(pts,all_matches=True)
        best=np.full(len(pts),len(self.segments),dtype=np.intp)
        np.minimum.at(best,pairs[0],pairs[1])
        assert (best<len(self.segments)).all()
        local=sh.line_locate_point(self.segments[best],pts)
        return self.prefix[best]+local,best

def ms(f,reps=7):
    vals=[]
    for _ in range(reps):
        a=perf_counter_ns(); f(); vals.append((perf_counter_ns()-a)*1e-6)
    return median(vals)

def exact_scores(v,q):
    def score(a,b):
        x,y=b[0]-a[0],b[1]-a[1]
        u,w=q[0]-a[0],q[1]-a[1]
        n=x*x+y*y
        t=Fraction(u*x+w*y,n) if n else Fraction(0)
        t=max(0,min(1,t))
        return (u-t*x)**2+(w-t*y)**2
    return [score(a,b) for a,b in zip(v,v[1:])]

def fixtures(lib):
    rng=Random(20261204)
    cases=[
      ([(0,0),(2,2),(2,0),(0,2)], [(1,1)]),
      ([(0,0),(2,0),(0,0),(2,0)], [(1,0),(1,1),(2,0)]),
      ([(0,0),(0,0),(4,0),(4,0)], [(0,0),(0,1),(4,0),(2,2)]),
      ([(0,0),(0,0),(0,0)],[(0,0),(1,1)]),
    ]
    for rep in range(250):
        v=[(rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(20)]
        qs=[(rng.randrange(-4,5),rng.randrange(-4,5)) for _ in range(17)]
        cases.append((v,qs))
    size=ds=dn=legacy_delta=legacy_formula_delta=wrong_dist_s=wrong_dist_native=0
    max_disagreement=0.
    for v,qs in cases:
        scores=[exact_scores(v,q) for q in qs]
        ref=np.asarray([row.index(min(row)) for row in scores])
        V=np.ascontiguousarray(v,dtype=float); Q=np.ascontiguousarray(qs,dtype=float)
        pts=sh.points(Q)
        idx=ShapelyIndex(V)
        g,gs=idx.query(pts)
        legacy=sh.line_locate_point(sh.LineString(V),pts)
        with_ctypes=Native(lib,V,True)
        try:
            v0,i0=with_ctypes.query(Q,0)
            v1,i1=with_ctypes.query(Q,1)
            v2,i2=with_ctypes.query(Q,2)
        finally:
            with_ctypes.close()
        np.testing.assert_array_equal(i0,i1)
        np.testing.assert_array_equal(i0,i2)
        np.testing.assert_array_equal(v0,v1)
        np.testing.assert_array_equal(v0,v2)
        ds+=int(np.count_nonzero(gs!=ref))
        dn+=int(np.count_nonzero(i0!=ref))
        wrong_dist_s+=sum(row[i]!=row[j] for row,i,j in zip(scores,gs,ref))
        wrong_dist_native+=sum(row[i]!=row[j] for row,i,j in zip(scores,i0,ref))
        legacy_delta+=int(np.count_nonzero(np.abs(g-legacy)>1e-9))
        legacy_formula_delta+=int(np.count_nonzero(np.abs(v0-legacy)>1e-9))
        max_disagreement=max(max_disagreement,float(np.max(np.abs(g-legacy))))
        size+=len(Q)
    print('fixtures',dict(n=size,shapely_tree_segment_vs_exact=ds,native_segment_vs_exact=dn,
         shapely_tree_chainage_vs_stock=legacy_delta,native_chainage_vs_stock=legacy_formula_delta,
         geos_not_exact_minimum=wrong_dist_s,native_not_exact_minimum=wrong_dist_native,
         max_tree_vs_stock=max_disagreement),flush=True)

def workflow(lib,name,v,q):
    line=sh.LineString(v)
    idx=ShapelyIndex(v)
    scan=Native(lib,v,False)
    tree=Native(lib,v,True)
    try:
        pts=sh.points(q)
        f=sh.line_locate_point(line,pts)
        p,pseg=idx.query(pts)
        d,di=scan.query(q,0)
        a,ai=tree.query(q,1)
        b,bi=tree.query(q,2)
        np.testing.assert_array_equal(di,ai)
        np.testing.assert_array_equal(di,bi)
        np.testing.assert_array_equal(d,a)
        np.testing.assert_array_equal(d,b)
        print('workflow',name,dict(n=len(q),segments=len(v)-1,length_m=float(sh.length(line)),
             shapely_tree_max_m=float(np.max(np.abs(f-p))),native_max_m=float(np.max(np.abs(f-d))),
             shapely_tree_bit_identical=int(np.count_nonzero(f.view(np.uint64)==p.view(np.uint64))),
             native_bit_identical=int(np.count_nonzero(f.view(np.uint64)==d.view(np.uint64))),
             native_and_tree_segment_matches=int(np.count_nonzero(di==pseg)),
             shapely_tree_outliers=int(np.count_nonzero(np.abs(f-p)>1e-7)),
             native_outliers=int(np.count_nonzero(np.abs(f-d)>1e-7))),flush=True)
        def nb(build):
            a=Native(lib,v,build);a.close()
        def sh_cold(qn):
            return ShapelyIndex(v).query(sh.points(qn))
        def n_cold(qn,k):
            a=Native(lib,v,k!=0)
            try: return a.query(qn,k)
            finally: a.close()
        print('build_ms',json.dumps(dict(name=name,line=ms(lambda:sh.LineString(v)),
              shapely_tree=ms(lambda:ShapelyIndex(v)),native_scan=ms(lambda:nb(False)),
              native_tree=ms(lambda:nb(True)))),flush=True)
        for num in sorted(set([1,min(10,len(q)),min(100,len(q)),min(1000,len(q)),len(q)])):
            inds=np.linspace(0,len(q)-1,num,dtype=int)
            qn=np.ascontiguousarray(q[inds]); pn=sh.points(qn)
            print('speed_ms',json.dumps(dict(name=name,n=num,
                stock_warm=ms(lambda:sh.line_locate_point(line,pn)),
                shapely_tree_warm=ms(lambda:idx.query(pn)),
                native_scan_warm=ms(lambda:scan.query(qn,0)),
                native_tree_warm=ms(lambda:tree.query(qn,1)),
                native_seeded_warm=ms(lambda:tree.query(qn,2)),
                stock_cold=ms(lambda:sh.line_locate_point(sh.LineString(v),sh.points(qn))),
                shapely_tree_cold=ms(lambda:sh_cold(qn)),
                native_scan_cold=ms(lambda:n_cold(qn,0)),
                native_tree_cold=ms(lambda:n_cold(qn,1)),
                native_seeded_cold=ms(lambda:n_cold(qn,2)))),flush=True)
    finally:
        scan.close();tree.close()

if __name__=='__main__':
    native=compilelib()
    print('Shapely',sh.__version__,'GEOS',sh.geos_version_string,'NumPy',np.__version__,flush=True)
    fixtures(native)
    v,q=load()
    workflow(native,'Seattle full',v,q)
    workflow(native,'Seattle short prefix',v[:12],q[:100])
