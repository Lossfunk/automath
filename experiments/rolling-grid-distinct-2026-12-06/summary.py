"""One-pass or near-boundary cases: direct count plus matched query telemetry."""
from bench import q
import duckdb,sys,time,statistics
from pathlib import Path
source=str(Path(sys.argv[1]).resolve()).replace("'","''")
c=duckdb.connect(config={'threads':4})
for s,w in ((60,30),(3600,24),(60,1)):
    baseline=q('gaps',s,w,31*86400//s,source)
    suffix=baseline.split('         totals AS ')[0]
    print(s,w,'merged run boundaries',c.sql(suffix.rstrip().rstrip(',')+' SELECT count(*) FROM mix').fetchall()[0][0],flush=True)
    if w==1:
        simple=suffix.split('         mix AS')[0].split(', keys AS')[0]+''' , counts AS (
           SELECT b,count(DISTINCT r) n FROM raw CROSS JOIN LATERAL (SELECT (t+59)//60 b) GROUP BY b)
           SELECT g.k,coalesce(n,0) n FROM g LEFT JOIN counts ON g.k=counts.b ORDER BY g.k'''
        # Inline integer arithmetic (not per-row lateral operator).
        simple=simple.replace('SELECT b,count(DISTINCT r) n FROM raw CROSS JOIN LATERAL (SELECT (t+59)//60 b) GROUP BY b','SELECT (t+59)//60 b,count(DISTINCT r) n FROM raw GROUP BY b')
        timings=[]
        for i in range(4):
            a=time.perf_counter(); out=c.sql(simple).fetchall();timings.append((time.perf_counter()-a)*1000)
        assert out==c.sql(baseline).fetchall()
        print('aligned 1-minute direct group-by:',timings,statistics.median(timings),flush=True)
