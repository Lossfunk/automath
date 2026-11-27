#!/usr/bin/env python3
"""Independent BFS audit of both skeletons. Imports no generator or certificate."""
from functools import cache
from collections import Counter

points = [(l,i) for l in 'abc' for i in range(1,8)
          if (l,i) not in {('a',3),('a',7),('c',4),('c',7)}]
n = len(points)
def less(p,q):
    l,i=p
    k,j=q
    return ((l,k)==('a','b') and j-i in (0,1) or
            (l,k)==('b','c') and i-j in (0,1) or
            (l,k)==('a','c') and abs(i-j)<=1)
down = [sum(1<<j for j in range(n) if less(points[j],p)) for p in points]
neighbors = [sum(1<<j for j in range(n) if less(p,points[j]) or less(points[j],p))
             for p in points]
def indices(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
@cache
def connected(mask):
    if not mask:
        return False
    seen=pending=mask&-mask
    while pending:
        v=(pending&-pending).bit_length()-1
        pending^=1<<v
        add=neighbors[v]&mask&~seen
        seen|=add
        pending|=add
    return seen==mask
def skeleton(vs,order):
    a=[0]*len(vs)
    for i,x in enumerate(vs):
        for j in range(i):
            y=vs[j]
            if (not order or (x&y) in (x,y)) and connected(x^y):
                a[i]|=1<<j
                a[j]|=1<<i
    return a
def eccs(a):
    full=(1<<len(a))-1
    for i in range(len(a)):
        seen=pending=1<<i
        steps=0
        while seen!=full:
            reach=0
            for j in indices(pending):
                reach|=a[j]
            pending=reach&~seen
            assert pending
            seen|=pending
            steps+=1
        yield steps
I,A=[],[]
for mask in range(1<<n):
    if all(down[i]&mask==down[i] for i in indices(mask)):
        I.append(mask)
    if all(not (neighbors[i]&mask) for i in indices(mask)):
        A.append(mask)
assert n==17 and connected((1<<n)-1)
assert len(I)==len(A)==972
oi=Counter(eccs(skeleton(I,True)))
ca=Counter(eccs(skeleton(A,False)))
assert max(oi)==7 and max(ca)==5
print(f'{n} elements; {len(I)} ideals and {len(A)} antichains')
print('Order eccentricities:',sorted(oi.items()))
print('Chain eccentricities:',sorted(ca.items()))
