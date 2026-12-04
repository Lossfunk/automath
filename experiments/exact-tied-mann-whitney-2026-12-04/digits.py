"""Second corpus, fixed center pixel (3,3), digit classes 3 and 8."""
from sklearn.datasets import load_digits
from random import Random
from nativebench import native
from exact import test,blocks
from statistics import median
from time import perf_counter
import json

d=load_digits()
a=[int(x) for x in d.images[d.target==3,3,3]]
b=[int(x) for x in d.images[d.target==8,3,3]]
rng=Random(20261204)
c=native()
for k in (32,64):
    x,y=rng.sample(a,k),rng.sample(b,k)
    p=test(x,y); q,_=c(x,y); assert abs(float(p)-q)<=2e-12*float(p)
    g,*_=blocks(x,y)
    ts,ns=[],[]
    for _ in range(5):
        t=perf_counter();test(x,y);ts.append(perf_counter()-t)
        t=perf_counter();c(x,y);ns.append(perf_counter()-t)
    print(json.dumps(dict(k=k,levels=len(g),p=float(p),groupedMs=median(ts)*1000,nativeMs=median(ns)*1000)),flush=True)
