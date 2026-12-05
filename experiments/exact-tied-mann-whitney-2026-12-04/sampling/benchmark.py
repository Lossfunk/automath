"""End-to-end exact vs sampled two-sided tied Mann–Whitney on real and control data."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
import json
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter_ns
import numpy as np
import scipy
from scipy.stats import PermutationMethod, binom, mannwhitneyu
from exact import blocks, counts, test

BUDGETS = (99, 999, 9999, 99999)
WINE8 = ([6,4,6,5,5,5,5,6], [6,5,8,6,6,6,6,6])
NEAR32 = ([6,6,3,6,5,6,7,5,7,5,5,5,6,6,8,7,4,5,5,5,6,6,6,8,7,6,7,5,4,6,5,5],
          [6,6,6,8,5,7,7,7,6,6,4,6,7,7,6,8,5,6,6,9,6,5,7,7,5,7,5,5,6,8,6,6])

def mc_grouped(x,y,B,rng,method='marginals'):
    g,k,s,_=blocks(x,y)
    w,m=np.asarray(g,dtype=np.int64).T.copy()
    lo=hi=0
    for start in range(0,B,8192):
        take=rng.multivariate_hypergeometric(m,k,size=min(8192,B-start),method=method)
        statistic=take @ w
        lo += np.count_nonzero(statistic<=s)
        hi += np.count_nonzero(statistic>=s)
    return min(1,2*(min(lo,hi)+1)/(B+1))

def validate_grouping():
    # Compare grouped binomial weights with individual split counts, not sampled frequencies.
    for x,y in [(WINE8[0],WINE8[1]),([0,0,1,2],[2,3,3]),([0,0],[0,0,0])]:
        g,k,s,_=blocks(x,y)
        expanded=[w for w,m in g for _ in range(m)]
        exact_hist=Counter(sum(z) for z in combinations(expanded,k))
        grouped_hist=Counter()
        for a in product(*(range(m+1) for _,m in g)):
            if sum(a)==k:
                grouped_hist[sum(j*w for j,(w,_) in zip(a,g))]+=prod(comb(m,j) for j,(_,m) in zip(a,g))
        assert grouped_hist==exact_hist
        l,h,d,_=counts(g,k,s)
        assert (l,h,d)==(sum(c for w,c in exact_hist.items() if w<=s),
                         sum(c for w,c in exact_hist.items() if w>=s),sum(exact_hist.values()))
    print("grouped law: 3 complete histogram checks passed",flush=True)

def risk(x,y):
    g,k,s,_=blocks(x,y); l,h,n,_=counts(g,k,s)
    q,u=sorted([Fraction(l,n),Fraction(h,n)])
    exact_p=min(1,2*q)
    print("fixed dataset exact p",float(exact_p),flush=True)
    assert exact_p>Fraction(1,20)
    for B in BUDGETS:
        t=(B+1)//40-1
        a,b=binom.cdf(t,B,float(q)),binom.cdf(t,B,float(u))
        print("risk bounds",B,repr(a),repr(min(1,a+b)),flush=True)

def methods():
    out={"exact":test}
    for B in BUDGETS:
        out[f"grouped_{B}"]=lambda x,y,B=B:mc_grouped(x,y,B,np.random.default_rng(51))
        if B<=9999:
            out[f"count_{B}"]=lambda x,y,B=B:mc_grouped(x,y,B,np.random.default_rng(51),method='count')
            out[f"scipy_{B}"]=lambda x,y,B=B:mannwhitneyu(x,y,method=PermutationMethod(n_resamples=B,batch=1024,rng=np.random.default_rng(51))).pvalue
    return out

def timer(fn,cases):
    start=perf_counter_ns()
    rounds=0
    while rounds==0 or perf_counter_ns()-start < 12_000_000:
        for x,y in cases: fn(x,y)
        rounds+=1
    return (perf_counter_ns()-start)/(rounds*len(cases)*1e6)

def panel(name,cases,rng):
    runs={k:[] for k in methods()}
    funcs=list(methods().items())
    for _,f in funcs: f(*cases[0])
    for _ in range(3):
        rng.shuffle(funcs)
        for k,f in funcs: runs[k].append(timer(f,cases))
    print("timing ms",name,len(cases),json.dumps({k:round(median(v),5) for k,v in runs.items()}),flush=True)

if __name__=="__main__":
    print("versions",scipy.__version__,np.__version__,flush=True)
    validate_grouping()
    risk(*WINE8); risk(*NEAR32)
    base=Path(__file__).resolve().parent.parent
    red=json.loads((base/"red.json").read_text())
    white=json.loads((base/"white.json").read_text())
    rng=Random(20261205)
    rndtime=Random(9264)
    for k in (8,32,128,256):
        cases=[(rng.sample(red,k),rng.sample(white,k)) for _ in range(5)]
        if k==8: cases[0]=WINE8
        if k==32: cases[0]=NEAR32
        panel(str(k)+" per group wine",cases,rndtime)
    pool=list(range(64))
    pool[-1]=pool[-2]
    cases=[]
    for _ in range(5):
        rng.shuffle(pool)
        cases.append((pool[:32],pool[32:]))
    panel("32 per group synthetic one tied pair",cases,rndtime)
