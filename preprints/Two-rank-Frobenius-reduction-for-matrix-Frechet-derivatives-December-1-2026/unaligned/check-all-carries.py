"""Exact independent modular rank and coefficient checks for arbitrary sizes."""
from math import comb
from random import Random

def mul(A, B, m, n, p):
    C = {}
    for (i,j), a in A.items():
        for (x,y), b in B.items():
            if i+x<m and j+y<n:
                t=(i+x,j+y)
                C[t]=(C.get(t,0)+a*b)%p
    return {t:v for t,v in C.items() if v}

def power(A, ell, m, n, p):
    Z={(0,0):1}
    for _ in range(ell):
        Z=mul(Z,A,m,n,p)
    return Z

def divided(P,f,m,n,p):
    return {(i,j):f[(i+j+1)//P]%p for i in range(m) for j in range(n)
            if (i+j+1)%P==0 and (i+j+1)//P<len(f) and f[(i+j+1)//P]%p}

def rank(rows, cols, E, p):
    piv={}
    for u,v in cols:
        col=[E.get((a-u,b-v),0) for a,b in rows]
        for i,x in enumerate(col):
            if x==0: continue
            if i not in piv:
                t=pow(x,-1,p)
                piv[i] = [a*t%p for a in col]
                break
            col[i:] = [(a-x*b)%p for a,b in zip(col[i:],piv[i][i:])]
    return len(piv)

def check(m,n,p,P,f,ell):
    q,r=divmod((P-1)*ell,P)
    big=power(divided(P,f,m,n,p),ell,m,n,p)
    M,N=(m+P-1)//P,(n+P-1)//P
    D={(1,0):1,(0,1):p-1}
    B=mul(power(D,q,M,N,p),power(divided(1,f,M,N,p),ell,M,N,p),M,N,p)
    formula={}
    inds=[(u,v) for u in range(m) for v in range(n)]
    grades=[[] for _ in range(P)]
    for i,j in inds:
        grades[(i+j)%P].append((i,j))
        k,l=i%P,j%P
        if k+l==r:
            c=(-1)**l*comb(r,k)*B.get((i//P,j//P),0)%p
            if c: formula[i,j]=c
    assert all(len(g)<=m*((n+P-1)//P) and len(g)<=n*((m+P-1)//P) for g in grades)
    assert formula==big
    direct=rank(inds,inds,big,p)
    split=[rank(grades[(g+r)%P],grades[g],formula,p) for g in range(P)]
    assert direct==sum(split)
    return r,direct,split,[len(g) for g in grades]

if __name__ == "__main__":
    rng=Random(491359)
    count=nonzero=unaligned=0
    for p in [2,3,5,7]:
        for P in [p,p**2]:
            for _ in range(40):
                m,n=[rng.randrange(1,13) for _ in range(2)]
                ell=rng.randrange(0,7)
                f=[rng.randrange(p) for _ in range(rng.randrange(2,8))]
                c,*_=check(m,n,p,P,f,ell)
                count+=1
                nonzero+=c!=0
                unaligned+=m%P!=0 or n%P!=0
    print(f"{count} exact comparisons; {nonzero} nonzero carries; {unaligned} with an unaligned side.")
    for ell in range(5):
        print("11x13, P=4, f=z^4+z^8: ",ell,check(11,13,2,4,[0,1,1],ell))
