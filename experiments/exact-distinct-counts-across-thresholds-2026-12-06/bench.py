import hashlib,json,sys,time,resource
import duckdb as dd

def sql(method,K,source,lo=500,step=100):
    cuts=[lo+i*step for i in range(K)]
    if method in ('native','off'):
        expr=','.join(f'count(distinct k) filter (where m>={a}) c{i}' for i,a in enumerate(cuts))
        return f'select g,h,count(*) n,sum(v) amount,{expr} from {source} group by g,h order by g,h'
    head=f'with peaks as (select g,h,k,max(m) mx,count(*) n,sum(v) amount from {source} group by g,h,k)'
    if method=='peaks':
        expr=','.join(f'count(k) filter (where mx>={a}) c{i}' for i,a in enumerate(cuts))
        return f'{head} select g,h,sum(n)::bigint n,sum(amount) amount,{expr} from peaks group by g,h order by g,h'
    hist=f'''{head}, histogram as (
      select g,h,case when mx is null or mx < {lo} then -1
                          else least({K-1},(mx-({lo}))//{step}) end bucket,
      count(k) num_keys,sum(n) n,sum(amount) amount
      from peaks group by g,h,bucket
    )'''
    if method=='hist':
        expr=','.join(f'coalesce(sum(num_keys) filter (where bucket>={i}),0)::bigint c{i}' for i in range(K))
        return f'{hist} select g,h,sum(n)::bigint n,sum(amount) amount,{expr} from histogram group by g,h order by g,h'
    if method=='suffix':
        expr=','.join(f'coalesce(max(cumulative) filter (where bucket={i}),0)::bigint c{i}' for i in range(K))
        return f'''{hist}, group_ids as (select distinct g,h from histogram),
        grid as (
          select g,h,bucket,num_keys,n,amount from histogram
          union all
          select g,h,range bucket,0 num_keys,0 n,NULL::hugeint amount from group_ids cross join range({K})
        ), accum as (
          select *,sum(num_keys) over
             (partition by g,h order by bucket desc range between unbounded preceding and current row) cumulative
          from grid
        )
        select g,h,sum(n)::bigint n,sum(amount) amount,{expr} from accum group by g,h order by g,h'''
    raise ValueError(method)

def joint(method,K,source):
    fares=[500+400*i for i in range(K)]
    dist=[25+25*j for j in range(K)]
    if method in ('native','off'):
        expr=','.join(f'count(distinct k) filter (where m>={a} and u>={b}) c{i}_{j}'
                      for i,a in enumerate(fares) for j,b in enumerate(dist))
        return f'select g,h,count(*) n,sum(v) amount,{expr} from {source} group by g,h order by g,h'
    if method=='jband':
        by_band=f"""bands as (
          select g,h,k,case when m is null or m<500 then -1 else least({K-1},(m-500)//400) end band,
                 count(*) n,sum(v) amount,max(u) u from {source} group by g,h,k,band
         )"""
        args=[str(i) for i in range(K)]; value='band'; base='bands'
        agg='sum(n) n,sum(amount) amount'
    else:
        assert method=='joint'
        by_band=""
        args=list(map(str,fares));value='m';base=source
        agg='count(*) n,sum(v) amount'
    inner=','.join(f'max(u) filter(where {value}>={a}) mx{i}' for i,a in enumerate(args))
    outer=','.join(f'count(k) filter (where mx{i}>={b}) c{i}_{j}'
                   for i in range(K) for j,b in enumerate(dist))
    sep=by_band+", " if by_band else ""
    return f"""with {sep}peaks as (
      select g,h,k,{agg},{inner} from {base} group by g,h,k
    ) select g,h,sum(n)::bigint n,sum(amount) amount,{outer} from peaks group by g,h order by g,h"""
def open_db(memory='768MB',threads=4):
    return dd.connect(config={'memory_limit':memory,'max_temp_directory_size':'1GiB',
                             'threads':threads,'temp_directory':'.tmp'})

def prep(path):
    d=open_db('2GB')
    d.execute("""
    copy (
    select date_diff('day',date '2025-01-01',tpep_pickup_datetime::date)::integer g,
    PULocationID::integer h,DOLocationID::integer k,
    round(fare_amount*100)::integer m,round(fare_amount*100)::bigint v,
    case when trip_distance between 0 and 100 then round(trip_distance*100)::integer end u
    from read_parquet($f)
    where tpep_pickup_datetime >= '2025-01-01' and tpep_pickup_datetime < '2025-02-01'
    and (fare_amount between -1000 and 1000 or fare_amount is null)
    order by g
    ) to 'trips.parquet' (compression 'zstd', compression_level 3, row_group_size 131072)
    """,{'f':path})
    print(d.sql("select count(*),count(v),count(k),count(distinct (g,h,k)) from 'trips.parquet'").fetchall())

def controls():
    c=open_db()
    c.execute("""create temp table controls as
       select case when i%7=0 then null else (i%233)//8 end g,
              case when i%11=0 then null else i%6 end h,
              case when i%9=0 then null else i%31 end k,
              case when i%13=0 or i%6=0 then null else (i%53)-33 end m,
              case when i%19=0 or i%6=1 then null else (i%99)-55 end v,
              case when i%17=0 then null else i%800 end u
       from range(6000) x(i)""")
    for n in [1,4,16,32,64]:
        ref=c.sql(sql('native',n,'controls',-20,3)).fetchall()
        for m in ('peaks','hist','suffix'):
            out=c.sql(sql(m,n,'controls',-20,3)).fetchall()
            assert out==ref,(m,n)
    for n in [2,4,8]:
        ref=c.sql(joint('native',n,'controls')).fetchall()
        for mode in ('joint','jband'):
            assert c.sql(joint(mode,n,'controls')).fetchall()==ref
    assert c.sql("select 1 where not exists (select 1 from (values (1,0),(0,1)) t(x,y) where x>=1 and y>=1)").fetchall()==[(1,)]
    print('Passed nullable group/key/measure/sum, mixed-sign thresholds in 6000 rows')
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='prepare':
        prep(sys.argv[2]);sys.exit()
    if mode=='check':
        controls();sys.exit()
    K=int(sys.argv[2]); limit=sys.argv[3] if len(sys.argv)>3 else '768MB'
    c=open_db(limit)
    joint_mode=mode.startswith('j-')
    mode=mode[2:] if joint_mode else mode
    if mode=='off':c.execute("set disabled_optimizers='distinct_aggregate_rewrite'")
    query=(joint if joint_mode else sql)(mode,K,"'trips.parquet'")
    name="j-"+mode if joint_mode else mode
    c.execute("PRAGMA enable_profiling='json'")
    c.execute("PRAGMA profiling_output='profile.json'")
    start=time.perf_counter()
    try:
        rows=c.sql(query).fetchall()
    except dd.OutOfMemoryException as e:
        print(name,K,"OOM",str(e).splitlines()[0],flush=True);sys.exit()
    elapsed=time.perf_counter()-start
    mem=json.load(open('profile.json'))
    print(name,K,len(rows),round(elapsed,5),mem['system']['peak_buffer_memory'],
        mem['system']['peak_temp_dir_size'],resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        hashlib.sha256(repr(rows).encode()).hexdigest(),flush=True)
