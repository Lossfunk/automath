from pathlib import Path
import tempfile
import random
import duckdb as d
import numpy as np
from bench import q,cpp
rng=random.Random(61206)
fixtures=0
selections=0
with tempfile.TemporaryDirectory() as folder:
    c=d.connect(config={'threads':1})
    c.execute('''create table tape(t integer, p integer, z integer)''')
    for i in range(48):
        n=rng.randrange(180)
        events=[(rng.randrange(-20,301),rng.choice([None,1,1,2,3,265,266]),rng.choice([None,1,4,8,265])) for _ in range(n)]
        events.extend([(0,1,2),(0,1,2),(9,1,2),(10,1,2),(11,3,2),(20,1,2),(20,None,2)])
        c.execute('DELETE FROM tape')
        c.executemany('insert into tape values (?,?,?)',events)
        path=(Path(folder)/'case.parquet').as_posix()
        c.execute(f"""COPY (SELECT TIMESTAMP '2025-01-01' + INTERVAL '1 second'*t AS tpep_pickup_datetime,
           p PULocationID,z DOLocationID FROM tape) TO '{path}' (FORMAT PARQUET)""")
        for s,w in [(10,1),(10,2),(17,4),(17,11)]:
            n=1+(301+s-1)//s
            ref=[]
            for k in range(n):
                ref.append(len({(p,z) for t,p,z in events if 
                                p is not None and 1<=p<=265 and z is not None and 1<=z<=265 and
                                t>=0 and (k-w)*s<t<=k*s}))
            for m in ('native','bucket_window','delta','gaps','gaps_unique','join'):
                actual=[v for _,v in c.execute(q(m,s,w,n-1,path)).fetchall()]
                assert actual==ref,(m,i,s,w,actual,ref)
            for m in ('roll','dense','delta_cpp'):
                actual,_=cpp(c,m,s,w,n-1,path)
                assert np.array_equal(actual,ref),(m,i,s,w,actual,ref)
            fixtures+=1
            selections+=len(ref)
print(f'Validated {fixtures} fixtures, {selections} grid positions, 9 methods vs exact set oracle')
