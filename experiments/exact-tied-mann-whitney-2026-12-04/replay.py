"""Run exact audits and generate reproducible fixtures for the R comparator."""
from exact import test, blocks, counts
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from collections import Counter
import json
from random import Random
from time import perf_counter
from statistics import median
from scipy.stats import mannwhitneyu, PermutationMethod, rankdata

def brute_counts(x,y):
    score=[int(2*r) for r in rankdata(x+y)]
    obs=sum(score[:len(x)])
    sums=[sum(score[i] for i in subset) for subset in combinations(range(len(score)),len(x))]
    return sum(t<=obs for t in sums),sum(t>=obs for t in sums),len(sums)

def audit():
    audited=0
    first_flip=None
    for n in range(2,10):
        for k in range(1,n):
            for x in combinations_with_replacement(range(3),k):
                for y in combinations_with_replacement(range(3),n-k):
                    lo,hi,den=brute_counts(x,y)
                    g,q,s,swap=blocks(x,y)
                    l,h,d,_=counts(g,q,s)
                    assert (lo,hi,den)==(h,l,d) if swap else (lo,hi,den)==(l,h,d)
                    p=min(Fraction(1),Fraction(2*min(lo,hi),den))
                    if first_flip is None and len(set(x+y)) < n:
                        p0=mannwhitneyu(x,y,method='exact').pvalue
                        if (p0<=0.05)!=(p<=Fraction(1,20)):
                            first_flip=(x,y,p0,str(p))
                    audited+=1
    print('exhaustive cases',audited,'first .05 discrepancy',first_flip,flush=True)

def fixtures():
    red=json.load(open('red.json')); white=json.load(open('white.json'))
    print('histograms',Counter(red),Counter(white),flush=True)
    rng=Random(20261204)
    out=[]
    for k in (8,16,32,64,96,128,192,256):
        for trial in range(3):
            x=rng.sample(red,k)
            y=rng.sample(white,k)
            g,q,s,swap=blocks(x,y)
            ts=[]
            for rep in range(3):
                t=perf_counter(); p=test(x,y);ts.append(perf_counter()-t)
            _,_,_,peak=counts(g,q,s)
            out.append(dict(k=k,trial=trial,x=x,y=y,g=len(g),peak=peak,p=float(p),rational=str(p),ms=median(ts)*1000,approx=mannwhitneyu(x,y,method='asymptotic').pvalue))
            print(k,trial,len(g),peak,out[-1]['ms'],float(p),flush=True)
    with open('cases-fast.json','w') as f: json.dump(out,f)
    case=out[0]
    t=perf_counter()
    res=mannwhitneyu(case['x'],case['y'],method=PermutationMethod(n_resamples=float('inf'),batch=256))
    print('scipy exhaustive real k=8',perf_counter()-t,res.pvalue,case['p'],flush=True)
    assert abs(res.pvalue-case['p'])<1e-14

if __name__=='__main__':
    audit()
    fixtures()
