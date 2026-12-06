import argparse, hashlib, statistics, time, resource
from pathlib import Path
import numpy as np
import duckdb as d

def q(method,s,w,maxk, source):
    # Epoch = January 1 midnight. Only input from the month is present.
    # minute anchors k = 0,1,..., inclusive of February 1 midnight.
    base=f"""raw AS (
      SELECT date_diff('second', TIMESTAMP '2025-01-01', tpep_pickup_datetime) t,
          (PULocationID*266+DOLocationID)::integer r
      FROM read_parquet('{source}')
      WHERE tpep_pickup_datetime >= TIMESTAMP '2025-01-01' AND tpep_pickup_datetime < TIMESTAMP '2025-02-01'
      AND PULocationID BETWEEN 1 AND 265 AND DOLocationID BETWEEN 1 AND 265),
      g AS (FROM range({maxk+1}) gr(k)),
      u AS (SELECT DISTINCT (t+{s-1})//{s} b,r FROM raw)"""
    if method=='native':
        return f"""WITH {base}, combined AS (
           SELECT t x,r,false anchor FROM raw UNION ALL SELECT k*{s},NULL,true FROM g),
          report AS (
          SELECT x,anchor,count(DISTINCT r) OVER (ORDER BY x RANGE BETWEEN {w*s-1} PRECEDING AND CURRENT ROW) n
          FROM combined) SELECT x//{s} k,n FROM report WHERE anchor ORDER BY k"""
    if method=='bucket_window':
        return f"""WITH {base}, combined AS (
           SELECT b x,r,false anchor FROM u UNION ALL SELECT k,NULL,true FROM g),
          report AS (
          SELECT x,anchor,count(DISTINCT r) OVER (ORDER BY x RANGE BETWEEN {w-1} PRECEDING AND CURRENT ROW) n
          FROM combined) SELECT x k,n FROM report WHERE anchor ORDER BY k"""
    if method=='join':
        return f"""WITH {base} SELECT g.k,count(DISTINCT r) n FROM g
          LEFT JOIN u ON b BETWEEN g.k-{w}+1 AND g.k GROUP BY g.k ORDER BY g.k"""
    if method=='delta':
        return f"""WITH {base}, cuts AS (
         SELECT b, least(b+{w}, lead(b,1,b+{w}) OVER (PARTITION BY r ORDER BY b)) e FROM u),
         mix AS (
           SELECT unnest([b,e]) k,unnest([1,-1]) a FROM cuts),
         totals AS (SELECT k,sum(a) a FROM mix GROUP BY k)
         SELECT g.k,sum(coalesce(totals.a,0)) OVER (ORDER BY g.k ROWS UNBOUNDED PRECEDING)::BIGINT n
         FROM g LEFT JOIN totals USING(k) ORDER BY g.k"""
    if method in ('gaps','gaps_unique'):
        # An interval start at b cancels a previous end at b if they touch.
        # Leave only the starts and ends of maximal active runs for each route.
        keyed = 'SELECT (t+'+str(s-1)+')//'+str(s)+' b,r FROM raw' if method=='gaps' else 'SELECT b,r FROM u'
        return f"""WITH {base}, keys AS ({keyed}), adjacent AS (
            SELECT b, lag(b) OVER wnd p, lead(b) OVER wnd nx FROM keys
            WINDOW wnd AS (PARTITION BY r ORDER BY b)),
         mix AS (
            SELECT b k, 1 a FROM adjacent WHERE p IS NULL OR p+{w}<b
            UNION ALL
            SELECT b+{w} k, -1 a FROM adjacent WHERE nx IS NULL OR b+{w}<nx),
         totals AS (SELECT k,sum(a) a FROM mix GROUP BY k)
         SELECT g.k,sum(coalesce(totals.a,0)) OVER (ORDER BY g.k ROWS UNBOUNDED PRECEDING)::BIGINT n
         FROM g LEFT JOIN totals USING(k) ORDER BY g.k"""
    if method=='blocks':
        return f"""WITH {base}, pos AS (SELECT b::integer b,r FROM u ORDER BY b) SELECT b,r FROM pos"""
    if method=='roll':
        return f"""WITH {base} SELECT t,r FROM raw ORDER BY t"""
    if method=='grouped':
        return f"""WITH {base} SELECT b,r FROM u ORDER BY r,b"""
    raise ValueError(method)

def cpp(c,method,s,w,maxk,source):
    import ctypes
    lib=ctypes.CDLL(str(Path(__file__).resolve().with_name('sweep.so')))
    typ=np.ctypeslib.ndpointer(dtype=np.int32,flags='C')
    call=getattr(lib,method)
    call.argtypes=[typ,typ,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int,typ]
    tbl=c.execute(q('roll' if method=='roll' else 'grouped' if method=='delta_cpp' else 'blocks',s,w,maxk,source)).fetchnumpy()
    a=np.ascontiguousarray(tbl['t' if method=='roll' else 'b'],dtype=np.int32)
    r=np.ascontiguousarray(tbl['r'],dtype=np.int32)
    out=np.zeros(maxk+1,dtype=np.int32)
    call(a,r,len(a),s,w,maxk,out)
    return out, len(a)

def execute(c,method,s,w,source):
    maxk=31*86400//s
    if method in ['roll','delta_cpp','dense']:
        return cpp(c,method,s,w,maxk,source)
    tbl=c.execute(q(method,s,w,maxk,source)).fetchnumpy()
    assert np.array_equal(tbl['k'],np.arange(maxk+1))
    return tbl['n'],None

def check(c,source):
    # Direct independent timestamp filtering on 32 deterministic grid ends each.
    for s,w in [(60,30),(3600,24),(300,1),(60,1)]:
        ref,_=execute(c,'delta',s,w,source)
        ends=np.r_[0,1,31*86400//s, np.random.default_rng(276).integers(2,31*86400//s,size=29)]
        q0=f"""WITH base as (select date_diff('second', TIMESTAMP '2025-01-01',tpep_pickup_datetime) t,
            PULocationID*266+DOLocationID r from read_parquet('{source}')
            where tpep_pickup_datetime >= TIMESTAMP '2025-01-01' AND tpep_pickup_datetime < TIMESTAMP '2025-02-01'
            AND PULocationID BETWEEN 1 AND 265 AND DOLocationID BETWEEN 1 AND 265),
            k as (SELECT unnest({ends.tolist()}) i)
            SELECT i,count(distinct r) FROM k LEFT JOIN base ON t<=i*{s} and t>i*{s}-{w*s} GROUP BY i"""
        for i,n in c.sql(q0).fetchall():
            assert ref[i]==n,(s,w,i,ref[i],n)
        print('spot checks',s,w,len(ends),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('source',type=Path)
    a.add_argument('method',choices=['native','bucket_window','delta','roll','dense','delta_cpp','gaps','gaps_unique','join','check','stats'])
    a.add_argument('seconds',type=int,nargs='?',default=60);a.add_argument('width',type=int,nargs='?',default=30)
    a.add_argument('--runs',type=int,default=3);a.add_argument('--threads',type=int,default=4)
    a.add_argument('--limit');a.add_argument('--no-spill',action='store_true')
    args=a.parse_args();source=str(args.source.resolve()).replace("'","''")
    cfg={'threads':args.threads}
    if args.limit: cfg['memory_limit']=args.limit
    if args.no_spill: cfg['temp_directory']=''
    c=d.connect(config=cfg)
    if args.method=='check':
        check(c,source)
    elif args.method=='stats':
        prefix=q('grouped',args.seconds,args.width,31*86400//args.seconds,source).split(', pos AS')[0].rsplit(' SELECT b,r',1)[0]
        print(c.sql(prefix+' SELECT (SELECT count(*) FROM raw),count(*),count(distinct r) FROM u').fetchall())
    else:
        times=[]; outs=[]
        for _ in range(args.runs):
            t=time.perf_counter()
            out,num=execute(c,args.method,args.seconds,args.width,source)
            times.append(round((time.perf_counter()-t)*1000,3))
            outs.append(hashlib.sha256(np.asarray(out,dtype='<i8').tobytes()).hexdigest())
        assert len(set(outs))==1
        print(args.method,args.threads,args.seconds,args.width,times,'median_ms',statistics.median(times),
              'rss_mib',round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024,1),
              'rows',num,'outputs',len(out),'digest',outs[0],flush=True)
