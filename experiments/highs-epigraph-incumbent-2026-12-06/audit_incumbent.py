"""Check the saved incumbent against every original row in exact arithmetic."""
import sys
import numpy as np
import highspy as hs
from fractions import Fraction
from structure import read
_,lp,rows,_=read(False)
x=np.load(sys.argv[1] if len(sys.argv)>1 else "repaired-best.npy")
def F(x): return Fraction(float(x))
v=list(map(F,x))
rl,ru=lp.row_lower_,lp.row_upper_
lb,ub=lp.col_lower_,lp.col_upper_
worst_row=Fraction(0);row_id=-1
for j,row in enumerate(rows):
    z=sum(F(a)*v[c] for c,a in row)
    err=max(F(rl[j])-z if np.isfinite(rl[j]) else 0,
            z-F(ru[j]) if np.isfinite(ru[j]) else 0,0)
    if err>worst_row:worst_row,row_id=err,j
worst_col=max(max(F(a)-y if np.isfinite(a) else 0,y-F(b) if np.isfinite(b) else 0,0)
              for y,a,b in zip(v,lb,ub))
worst_int=max(abs(y-round(y)) for y,j in zip(v,lp.integrality_) if j==hs.HighsVarType.kInteger)
obj=F(lp.offset_)+sum(F(c)*y for c,y in zip(lp.col_cost_,v))
print("objective",float(obj),"max original row violation",float(worst_row),
      "row",row_id,"max bound violation",float(worst_col),
      "max integrality residual",float(worst_int))
assert max(worst_row, worst_col, worst_int)<=Fraction(1,1000000)
