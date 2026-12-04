from random import Random
from sklearn.datasets import load_digits
d=load_digits()
a=[int(x) for x in d.images[d.target==3,3,3]]
b=[int(x) for x in d.images[d.target==8,3,3]]
rng=Random(20261204)
with open("pixels.tsv","w") as f:
    for k in (32,64):
        x,y=rng.sample(a,k),rng.sample(b,k)
        print(k,'pixel',','.join(map(str,x)),','.join(map(str,y)),sep='\t',file=f)
