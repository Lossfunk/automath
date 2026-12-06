import csv, hashlib, json
from pathlib import Path
from decimal import Decimal
from urllib.request import urlretrieve
p=Path(__file__).resolve().parent
f=p/'danish.csv'
if not f.exists():
    urlretrieve('https://raw.githubusercontent.com/vincentarelbundock/Rdatasets/master/csv/evir/danish.csv',f)
assert hashlib.sha256(f.read_bytes()).hexdigest()=='183cd3848014fd6e4a1f17e411b498c77049d70d8dcaaafedc35fe215c572288'
with f.open() as fi:
    d=[int((Decimal(r['dat'])*1000000).to_integral_value()) for r in csv.DictReader(fi)][:2166]
def save(name,x):
    if len(x)%2: x=x[:-1]
    (p/(name+'.txt')).write_text(' '.join(map(str,x))+'\n')
save('danish',d)
save('small',[-4,-4,-4,0,1,8,9,12])
for color in ['red','white']:
    q=p.parent/'exact-tied-mann-whitney-2026-12-04'/(color+'.json')
    if q.exists():
        save(color,json.loads(q.read_text()))
    else:
        raw=p/('winequality-'+color+'.csv')
        if not raw.exists():urlretrieve('https://archive.ics.uci.edu/ml/machine-learning-databases/wine-quality/'+raw.name,raw)
        with raw.open() as fi: save(color,[int(row['quality']) for row in csv.DictReader(fi,delimiter=';')])
