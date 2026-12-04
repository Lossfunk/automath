from pathlib import Path
from datetime import datetime
import csv,sys
import pyarrow.parquet as pq
from queries import ours

source=Path(sys.argv[1])
day=datetime(2025,1,1)
epoch=datetime(1970,1,1)
cols=['tpep_pickup_datetime','PULocationID','DOLocationID','payment_type']
n=0
with open('day.csv','w',newline='') as f:
    w=csv.writer(f,lineterminator='\n')
    for batch in pq.ParquetFile(source).iter_batches(columns=cols,batch_size=65536):
        d=batch.to_pydict()
        for stamp,pu,do,pay in zip(*(d[x] for x in cols)):
            if stamp is None or not day<=stamp<datetime(2025,1,2):
                continue
            ts=stamp-epoch
            t=ts.days*1440+ts.seconds//60
            k=pu*512+do if pu is not None and do is not None and 0<=pu<=511 and 0<=do<=511 else -1
            w.writerow([n,t,k,int(pay==1)])
            n+=1
assert n==90188,n
for L in (15,60):
    for mode in ('GROUP','TIES'):
        Path(f'query-{L}-{mode}.sql').write_text(ours(L,L,mode,coalesce=True).strip())
print(f'{n} trips projected')
