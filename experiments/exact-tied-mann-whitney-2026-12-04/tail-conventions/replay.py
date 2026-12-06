"""Reproduce seeded wine and fixed-profile decision comparisons."""
from collections import Counter
from json import load
from math import comb
from itertools import product
from pathlib import Path

root = Path(__file__).resolve().parent.parent
def read(name):
    with (root / (name + '.json')).open() as f:
        return load(f)

def histogram(z, k):
    items, start = [], 0
    for a,b in sorted(Counter(z).items()):
        items.append((a, 2*start+b+1, b))
        start += b
    h = Counter()
    for j in product(*(range(min(b,k)+1) for _,_,b in items)):
        if sum(j) == k:
            s, w = 0, 1
            for c,(_,r,b) in zip(j,items):
                s += c*r
                w *= comb(b,c)
            h[s] += w
    return h, {a:r for a,r,b in items}

def numerators(h, w, m):
    n=sum(h.values())
    d=2*min(sum(c for s,c in h.items() if s<=w),sum(c for s,c in h.items() if s>=w))
    a=sum(c for s,c in h.items() if abs(s-m)>=abs(w-m))
    return min(d,n),a,n

state=20261206
def sample(arr,k):
    global state
    idx=[]
    while len(idx)<k:
        state=(1664525*state+1013904223)%(1<<32)
        i=state*len(arr)//(1<<32)
        if i not in idx:
            idx.append(i)
    return [arr[i] for i in idx]

if __name__=='__main__':
    red,white=read('red'),read('white')
    for n,m,expected in [(8,8,0),(5,6,4),(8,12,8)]:
        diffs,unequal=0,0
        for _ in range(400):
            x,y=sample(red,n),sample(white,m)
            h,r=histogram(x+y,n)
            d,a,N=numerators(h,sum(r[v] for v in x),n*(n+m+1))
            diffs+=(20*d<=N)!=(20*a<=N)
            unequal+=d!=a
        assert diffs==expected and (n!=m or unequal==0)
        print(f'{n}:{m}: {diffs}/400 decisions differ; {unequal}/400 p-values differ')
    profiles, only_abs, only_doubled = 0,0,0
    for mask in range(1,(1<<10)-1):
        z=[0]
        for j in range(10):
            z.append(z[-1]+((mask>>j)&1))
        h,_=histogram(z,5)
        a_count,d_count,change=0,0,False
        for w,c in h.items():
            d,a,N=numerators(h,w,60)
            u,v=20*d<=N,20*a<=N
            a_count+=v*c
            d_count+=u*c
            only_abs+=(v and not u)*c
            only_doubled+=(u and not v)*c
            change|=u!=v
        assert max(a_count,d_count)*20<=N
        profiles+=change
    assert (profiles,only_abs,only_doubled)==(396,2592,160)
    print(f'{profiles}/1022 fixed profiles differ somewhere; {only_abs} centered-only and {only_doubled} doubled-only rejections')
