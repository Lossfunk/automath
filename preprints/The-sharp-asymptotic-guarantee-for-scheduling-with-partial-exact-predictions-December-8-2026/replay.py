"""Exact sanity checks for the shifted-rank perfect-forecast policy."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt
from random import Random

def part(x, indices):
    known=sorted(indices, key=lambda i:(x[i],i),reverse=True)
    unknown=[i for i in range(len(x)) if i not in indices]
    ans=sum(x)+sum(r*x[i] for r,i in enumerate(known))
    ans+=2*sum(min(x[i],x[j]) for i,j in combinations(unknown,2))
    for r,i in enumerate(known):
        anchor=isqrt(2*r*r) # zero-based form of 1+floor(sqrt(2)*(r-1))
        z=x[known[anchor]] if anchor < len(known) else 0
        ans+=sum((x[i] if z<x[j] else 0)+min(z,x[j]) for j in unknown)
    return ans

def expected(x,B): return F(sum(part(x,set(I)) for I in combinations(range(len(x)),B)),comb(len(x),B))

def check(x,B):
    n=len(x); optimum=sum(x)+sum(min(a,b) for a,b in combinations(x,2))
    f=F(B*(n-B),n*(n-1))*optimum if n>1 else 0
    side=expected(x,B)-(2-F(B,n))*optimum+3*f
    assert side <= 0 or side*side <= 8*f*f,(x,B,side,f)

count=0
for n in range(1,9):
    for x in combinations_with_replacement((1,2,9,100000),n):
        for B in range(n+1):
            check(x,B);count+=1
rng=Random(4478)
for it in range(250):
    n=rng.randrange(2,13)
    x=[rng.choice((1,3,200,8000,1000000,1000000000)) for _ in range(n)]
    check(x,rng.randrange(n+1));count+=1
print(count, 'all-subset exact comparisons to the irrational bound passed')
