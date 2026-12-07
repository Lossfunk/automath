exec(open("audit.py").read().split("for path in sorted")[0])
from climate_indices import lmoments
from fractions import Fraction as F
for sid,md in [('USW00023183',(3,21)),('USW00023169',(12,18))]:
  a=parse(Path(sid+'.dly'))[:30,slot[md]]
  raw=sorted(int(v) for v in a if np.isfinite(v) and v>0)
  n=len(raw)
  from math import comb
  b=[sum(F(comb(j,r)*x) for j,x in enumerate(raw))/F(n*comb(n-1,r)) for r in range(3)]
  print('exact',sid,md,raw, 'L2 L3', 2*b[1]-b[0],6*b[2]-6*b[1]+b[0])
  for c in (1.,.001):
    z=a/10*c
    est=lmoments._estimate_lmoments(z[z>0]); print(c,[float(v).hex() for v in est])
    try: print(compute.calculate_time_step_params(z))
    except Exception as e: print(type(e).__name__)
