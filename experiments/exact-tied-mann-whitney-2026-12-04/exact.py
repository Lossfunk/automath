"""Integer conditional Mann–Whitney exact tails for finite pooled ordinal scores."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, gcd
from functools import reduce

def blocks(x, y):
    cx, cy = Counter(x), Counter(y)
    combined = cx + cy
    n, start, groups, obs = len(x) + len(y), 0, [], 0
    if not x or not y: raise ValueError("two nonempty samples required")
    for v, m in sorted(combined.items()):
        w = 2*start + m + 1   # twice the average (one-based) rank
        groups.append((w, m))
        obs += cx[v] * w
        start += m
    low = groups[0][0]
    g = reduce(gcd, (w-low for w,m in groups)) or 1
    k = len(x)
    if k > len(y):
        obs, k = n*(n+1)-obs, len(y)
        swapped = True
    else:
        swapped = False
    return [((w-low)//g,m) for w,m in groups], k, (obs-k*low)//g, swapped

def counts_one(groups, k, obs):
    """Return inclusive lower/upper counts, denominator, peak stored states."""
    groups = sorted(groups, key=lambda p:p[1])
    n = sum(m for w,m in groups)
    F, remaining, peak = {(0,0):1}, n, 1
    for w,m in groups[:-1]:
        remaining -= m
        ways = [comb(m,j) for j in range(min(m,k)+1)]
        nxt = defaultdict(int)
        for (a,s),c in F.items():
            for j in range(max(0,k-a-remaining), min(m,k-a)+1):
                nxt[a+j,s+j*w] += c*ways[j]
        F = nxt
        peak = max(peak,len(F))
    w,m=groups[-1]
    ways=[comb(m,j) for j in range(min(m,k)+1)]
    lo=hi=tot=0
    for (a,s),c in F.items():
        j=k-a
        weight=c*ways[j]
        total=s+j*w
        if total <= obs: lo += weight
        if total >= obs: hi += weight
        tot += weight
    assert tot==comb(n,k)
    return lo,hi,tot,peak

def test(x,y,alternative='two-sided'):
    groups,k,s,swap=blocks(x,y)
    lo,hi,n,_=counts(groups,k,s)
    if swap: lo,hi=hi,lo
    t={'less':lo,'greater':hi,'two-sided':min(n,2*min(lo,hi))}[alternative]
    return Fraction(t,n)

def counts(groups,k,obs):
    """Collapse the two largest tie groups to exact cumulative weights."""
    if len(groups)<2:
        return counts_one(groups,k,obs)
    groups=sorted(groups,key=lambda p:p[1])
    (a,m),(b,l)=sorted(groups[-2:])
    n=sum(m for w,m in groups)
    F,remaining,peak={(0,0):1},n,1
    for w,z in groups[:-2]:
        remaining-=z
        ways=[comb(z,j) for j in range(min(z,k)+1)]
        nxt=defaultdict(int)
        for (used,s),c in F.items():
            for j in range(max(0,k-used-remaining),min(z,k-used)+1):
                nxt[used+j,s+j*w]+=c*ways[j]
        F=nxt
        peak=max(peak,len(F))
    A=[comb(m,j) for j in range(min(m,k)+1)]
    B=[comb(l,j) for j in range(min(l,k)+1)]
    prefixes={}
    low=high=tot=0
    for (used,s),c in F.items():
        t=k-used
        if t not in prefixes:
            first=max(0,t-l)
            pref=[0]
            for j in range(first,min(m,t)+1):
                pref.append(pref[-1]+A[j]*B[t-j])
            prefixes[t]=(first,pref)
        first,pref=prefixes[t]
        delta=s+t*b-obs
        cutoff_lo=-(-delta//(b-a))
        cutoff_hi=delta//(b-a)
        i=min(len(pref)-1,max(0,cutoff_lo-first))
        j=min(len(pref)-1,max(0,cutoff_hi+1-first))
        low+=c*(pref[-1]-pref[i])
        high+=c*pref[j]
        tot+=c*pref[-1]
    assert tot==comb(n,k)
    return low,high,tot,peak
