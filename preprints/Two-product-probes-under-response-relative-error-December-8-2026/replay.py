"""Synthetic exact integer/rational tensor-train replay. Requires NumPy."""
from fractions import Fraction as F
from itertools import product
from math import sqrt
from random import Random
import numpy as np

def mps(q):
    assert q % 4 == 0
    # Each two-bit factor is |00> - |11>. Across pair boundaries the rank is one.
    a=np.array([[[1,0],[0,1]]],dtype=object)
    b=np.array([[[1],[0]],[[0],[-1]]],dtype=object)
    u=[c.copy() for _ in range(q//2) for c in (a,b)]
    spike=np.array([[[1],[0]]],dtype=object)
    v=[spike.copy() for _ in range(q)]
    u[0] *=64
    v[0] *=1 << (q//4)
    # Block-diagonal sum of two tensor trains.
    out=[np.concatenate((u[0],v[0]),axis=2)]
    for ai,bi in zip(u[1:-1],v[1:-1]):
        z=np.zeros((ai.shape[0]+1,2,ai.shape[2]+1),dtype=object)
        z[:-1,:,:-1]=ai
        z[-1:,:,-1:]=bi
        out.append(z)
    out.append(np.concatenate((u[-1],v[-1]),axis=0))
    return out

def right_gram(cores):
    q=len(cores)
    gram=[None]*(q+1)
    gram[q]=np.array([[1]],dtype=object)
    for i in range(q-1,-1,-1):
        gram[i]=sum(c @ gram[i+1] @ c.T for c in (cores[i][:,b,:] for b in (0,1)))
    return gram

def sample(cores,gram,k,M):
    """Inverse dyadic CDF using only prefix segment masses, never entrywise enumeration."""
    v=np.array([1],dtype=object)
    passed=0
    z=int(gram[0][0,0])
    path=[]
    for i,c in enumerate(cores):
        left=v @ c[:,0,:]
        mass0=int(left @ gram[i+1] @ left.T)
        if k < ((passed+mass0)*M)//z:
            bit=0
            v=left
        else:
            bit=1
            passed+=mass0
            v=v @ c[:,1,:]
        path.append(bit)
    w=int(v[0])
    assert w!=0 and (passed*M)//z<=k<((passed+w*w)*M)//z
    return tuple(path),w

def explicit(cores,bits):
    v=np.array([1],dtype=object)
    for net,b in zip(cores,bits):
        v=v @ net[:,b,:]
    return int(v[0])

def small_check():
    q=4
    cores=mps(q)
    g=right_gram(cores)
    vectors=list(product((0,1),repeat=q))
    weights=[explicit(cores,b)**2 for b in vectors]
    z=sum(weights)
    M=32*(1<<q)
    assert z==g[0][0,0]
    cuts=[(sum(weights[:j])*M)//z for j in range(len(vectors)+1)]
    for k in range(M):
        j=next(j for j,b in enumerate(cuts[1:]) if k<b)
        b,a=sample(cores,g,k,M)
        assert b==vectors[j] and a*a==weights[j]
    return M

def big(q,rng):
    cores=mps(q)
    gram=right_gram(cores)
    N=1<<q
    S=1<<(q//2)
    roots=1<<(q//4)
    Z=64**2*S+128*roots+roots**2
    assert gram[0][0,0]==Z
    M=32*N
    bad_slots=M*(64+roots)**2//Z
    # The exact damped reply: y1 = gamma * W, W = 64 U + sqrt(S) e_0,
    # x = (1, 1/2)^{tensor q}, gamma = <U,x>/(64 S).
    # The relative error is exactly ||sqrt(S) e_0|| / ||64 U|| = 1/64.
    s=F(3,4)**(q//2)
    old=F(s*Z, 64*S*(64*s+roots))
    largest2=F(Z,S*(64+roots)**2)
    regular2=F(Z,S*64**2)
    assert largest2<F(85,100)**2 and old<F(85,100)
    assert F(85,100)**2 <= regular2 <= F(115,100)**2
    # Check both sides of the exact bad-slot boundary and ordinary samples.
    for k in [0,bad_slots-1,bad_slots,M-1]+[rng.randrange(M) for _ in range(48)]:
        b,w=sample(cores,gram,k,M)
        assert (not any(b))==(k<bad_slots)
        assert all(b[j]==b[j+1] for j in range(0,q,2))
        assert abs(w)==(64+roots if k<bad_slots else 64)
        # Second oracle reply y2 = (+/- U)/S, norm = 1/sqrt(S).
        est2=F(Z,S*w*w)
        assert (F(85,100)**2 <= est2 <= F(115,100)**2)==(k>=bad_slots)
    return N,float(old),sqrt(float(largest2)),sqrt(float(regular2)),1-float(F(bad_slots,M))

if __name__=="__main__":
    print(f"Exact match with enumerated inverse CDF on all {small_check()} tickets")
    rng=Random(1208)
    for q in (32,64,80):
        N,old,maxi,regular,rate=big(q,rng)
        print(f"q={q} N={N:,} max reply bond dimension=3, true trace=1")
        print(f"  one-probe exact-response formula: {old:.9g}")
        print(f"  two probes choosing largest coordinate: {maxi:.9g}")
        print(f"  two probes with weighted coordinate: {regular:.9g} on {rate:.6%} of slots")
