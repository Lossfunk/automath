"""Check saved row deletion certificates independently, using exact binary rationals."""
from fractions import Fraction
from pathlib import Path
import json
from structure import read
import numpy as np
_,lp,rows,_=read(False)
data=json.loads(Path("certificates.json").read_text())
d={int(k):v for k,v in data.items()}
lo,hi,rl,ru=lp.col_lower_,lp.col_upper_,lp.row_lower_,lp.row_upper_
def F(x):return Fraction(float(x))
def lower(row):
    assert np.isfinite(rl[row]) and not np.isfinite(ru[row])
    return {c:F(v) for c,v in rows[row]},F(rl[row])
for j,(typ,k,margin) in d.items():
    lhs,side=lower(j)
    if typ=="retained row":
        assert k not in d
        rhs,other=lower(k)
        ep=[c for c in lhs if not np.isfinite(hi[c])]
        assert len(ep)==1
        e=ep[0]
    elif typ=="column lower":
        e=k
        rhs,other={e:Fraction(1)},F(lo[e])
    else: raise AssertionError("bad certificate kind")
    assert lhs.pop(e)==1 and rhs.pop(e)==1
    diff=other-side
    for c in set(lhs).union(rhs):
        v=lhs.get(c,Fraction(0))-rhs.get(c,Fraction(0))
        assert np.isfinite(lo[c]) and np.isfinite(hi[c])
        diff+=min(v*F(lo[c]),v*F(hi[c]))
    assert diff==Fraction(margin) and diff>=0
print("Independently validated",len(d),"original-system redundancy certificates exactly")
