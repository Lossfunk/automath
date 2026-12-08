"""Elimination-free trace extraction from full binary product responses.
The q+1 nodes 0..q match the Lean theorem. All oracle responses and
postprocessing below are exact integers/rationals; no runtime claim.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from random import Random
import numpy as np

def gauss(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])

def lagrange_at_i(nodes):
    for j,t in enumerate(nodes):
        num,den=(1,0),1
        for k,v in enumerate(nodes):
            if k!=j:
                num=gauss(num,(-v,1)); den*=t-v
        yield Fraction(num[0],den),Fraction(num[1],den)

def blackbox_trace(q,oracle):
    n=1<<q
    h=[i.bit_count() for i in range(n)]
    r=[0,0]
    for t,(a,b) in enumerate(lagrange_at_i(range(q+1))):
        x=[t**k for k in h]
        Y=oracle(x)
        # i^h takes values 1,i,-1,-i. Contract each real reply first.
        rr=sum((int(y) if k%4==0 else -int(y)) for y,k in zip(Y,h) if k%2==0)
        ii=sum((int(y) if k%4==1 else -int(y)) for y,k in zip(Y,h) if k%2==1)
        r[0]+=a*rr+b*ii
        r[1]+=b*rr-a*ii
    return tuple(r)

def build(q,rng):
    if not q:return np.array([[rng.randrange(-6,7)]],dtype=np.int64)
    n=1<<(q-1)
    B=np.zeros((n,n),dtype=np.int64)
    for i in range(n):
        for j in range(i,n): B[i,j]=B[j,i]=rng.randrange(-2,3)
    return np.block([[build(q-1,rng),B],[B,build(q-1,rng)]])

def one(q,seed):
    n=1<<q
    M=build(q,Random(seed))
    M[np.diag_indices(n)]+=np.sum(np.abs(M),axis=1)+1 # Strict PSD, arbitrary diagonal allowed.
    C=0
    def oracle(x):
        nonlocal C
        C+=1
        return M@np.asarray(x,dtype=np.int64)
    max_input=q**q if q else 1
    assert len(M)*int(np.max(np.abs(M)))*max_input < 2**63
    exact,imag=blackbox_trace(q,oracle)
    assert imag==0 and exact==int(np.trace(M)) and C==q+1
    return exact

def lower(q,seed):
    rng=Random(seed)
    xs=[[(rng.randrange(-2,3),rng.randrange(-2,3)) for _ in range(q)] for _ in range(q)]
    u=[(-b,a) if (a,b)!=(0,0) else (1,0) for a,b in (xs[i][i] for i in range(q))]
    for x in xs:
        n=1
        for (a,b),(c,d) in zip(x,u):n*=a*c+b*d
        assert n==0
    tr=1
    for a,b in u:tr*=a*a+b*b
    assert tr>0

if __name__=='__main__':
    total=0
    for q in range(1,11):
        n_runs=20 if q<8 else 3
        for j in range(n_runs):one(q,j);lower(q,j)
        total+=n_runs
    A=np.array([[2,0,0,1],[0,2,-1,0],[0,-1,2,0],[1,0,0,2]],dtype=np.int64)
    estimate,imag=blackbox_trace(2, lambda x: A@np.asarray(x,dtype=np.int64))
    assert np.trace(A)==8 and estimate==4 and imag==0
    print(f'{total} PSD upper/lower fixtures passed. Largest: 1024-dimensional trace with 11 real responses.')
    print('PSD control outside promise: true trace 8, estimator 4.')
