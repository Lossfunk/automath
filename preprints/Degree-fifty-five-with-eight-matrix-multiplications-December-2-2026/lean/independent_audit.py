"""Audits scalar dual Jacobians independently of coefficient convolution.
Usage: python independent_audit.py [Eight Six Five]
"""
from pathlib import Path
import sys,json
def eval_direction(data,t,j,p):
    theta=data['x']
    U=[(1,0),(t,0)]
    def combine(indices):
        a,b=U[len(indices)]
        for i,k in enumerate(indices):
            u,v=U[i]
            a+=theta[k]*u
            b+=theta[k]*v+(u if k==j else 0)
        return a%p,b%p
    for L,R in data['ab']:
        a,b=combine(L);c,d=combine(R)
        U.append((a*c%p,(a*d+b*c)%p))
    first=data['L']
    return sum(theta[first+i]*v+(u if first+i==j else 0) for i,(u,v) in enumerate(U))%p

def det(A,p):
    A=[row[:] for row in A]
    d=1
    for i in range(len(A)):
        j=next((k for k in range(i,len(A)) if A[k][i]),None)
        if j is None: return 0
        if j!=i:
            A[i],A[j]=A[j],A[i]
            d=-d
        a=A[i][i]; u=pow(a,-1,p);d=d*a%p
        for r in range(i+1,len(A)):
            x=A[r][i]*u%p
            A[r]=[(e-x*g)%p for e,g in zip(A[r],A[i])]
    return d

for case in sys.argv[1:] or ['Eight','Six','Five']:
    data=json.loads(Path(case+'.json').read_text())
    for p in (101,103,1009):
        A=[[eval_direction(data,t,j,p) for j in data['s']] for t in range(data['D']+1)]
        if p==101:
            B=[[sum(c*pow(t,i,p) for i,c in enumerate(col))%p for col in zip(*data['J'])]
               for t in range(data['D']+1)]
            assert A==B
        print(case,p,det(A,p))
