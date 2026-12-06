"""Independent exact Python checks for 24 deterministic real groups."""
from bench import open_db,sql,joint
db=open_db()
groups=db.sql("select distinct g,h from 'trips.parquet' order by hash(g,h),g,h limit 24").fetchall()
for g,h in groups:
    base=f"(select * from 'trips.parquet' where g is not distinct from {g} and h is not distinct from {h})"
    rows=db.sql("select k,m,u,v from "+base).fetchall()
    def keys(a,b=None):
        return len({k for k,m,u,v in rows if k is not None and m is not None and m>=a
                    and (b is None or (u is not None and u>=b))})
    amt=[v for _,_,_,v in rows if v is not None]
    prefix=(g,h,len(rows),sum(amt) if amt else None)
    assert db.sql(sql("peaks",32,base)).fetchall()==[prefix+tuple(keys(500+100*i) for i in range(32))]
    assert db.sql(joint("joint",8,base)).fetchall()==[
        prefix+tuple(keys(500+400*i,25+25*j) for i in range(8) for j in range(8))]
print('Matched Python exact sets for 24 real groups at all 32 single and 64 joint thresholds.')
