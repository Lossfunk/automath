from fractions import Fraction as F
from itertools import product
import random
rng=random.Random(508)
solutions=lawchecks=scorechecks=0
small=[]
for h in range(1,21):
 k=2*h
 for m in range(26):
  x=F(m,52)
  e=(h*h-2*h*x+(2*h-1)*x*x)/(h*h-x)
  if not 0<=x<=e/2 or not F(k,k+1)<=e<=1:
   continue
  s=h+x
  bitgap=(s-e)*(k-s)
  d=e*k+bitgap
  lam=(e-2*x)*(k-e)/(k-e-2*(k-1)*x)
  g=lambda z:(e*(k-1)*z+(1-e)*z*z)/(k-e)
  score=lambda r:(sum(r)-e)*(sum(r)-k)-lam*(sum(t*t for t in r)-g(sum(r)))
  zero=[F(0)]*k
  middle=[F(1)]*h+[x]+[F(0)]*(h-1)
  low=[e]+[F(0)]*(k-1)
  full=[F(1)]*k
  p=[(bitgap/d,zero),(e*k/d,middle)]
  q=[(k*s*(k-s)/((k-e)*d),low),(e*s*(s-e)/((k-e)*d),full)]
  assert sum(w for w,_ in p)==sum(w for w,_ in q)==1
  for f in (sum, lambda r:sum(r)**2, lambda r:sum(t*t for t in r)):
   assert sum(w*f(r) for w,r in p)==sum(w*f(r) for w,r in q)
   lawchecks+=1
  if k<=8:
   def avg(r,i,j,b,c):
    hit=lambda u,b:u if b else 1-u
    if i==j: return sum(hit(t,b)*hit(t,c) for t in r)/k
    return sum(hit(u,b)*hit(v,c) for a,u in enumerate(r) for z,v in enumerate(r) if a!=z)/(k*(k-1))
   for i,j,b,c in product(range(k),range(k),range(2),range(2)):
    assert sum(w*avg(r,i,j,b,c) for w,r in p)==sum(w*avg(r,i,j,b,c) for w,r in q)
    lawchecks+=1
  assert score(zero)==e*k and score(middle)==-bitgap and score(low)==score(full)==0
  for _ in range(70):
   r=[F(rng.randrange(101),100) for _ in range(k)]
   i=rng.randrange(k); r[i]=max(r[i],e)
   assert -bitgap<=score(r)<=0
   scorechecks+=1
  if m==0 and k<=12: small.append((k,str(bitgap/d)))
  solutions+=1
print({'exact_root_cases':solutions,'law_checks':lawchecks,'score_checks':scorechecks,'e1_examples':small})
