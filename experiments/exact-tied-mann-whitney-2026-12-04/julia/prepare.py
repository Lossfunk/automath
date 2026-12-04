"""Build the same deterministic wine cases as the parent experiment."""
import json
from random import Random
rng=Random(20261204)
red=json.load(open('../red.json'));white=json.load(open('../white.json'))
with open('wine.tsv','w') as f:
    for k in (8,16,32,64,96,128,192,256):
        for trial in range(3):
            x,y=rng.sample(red,k),rng.sample(white,k)
            print(k,trial,','.join(map(str,x)),','.join(map(str,y)),sep='\t',file=f)
