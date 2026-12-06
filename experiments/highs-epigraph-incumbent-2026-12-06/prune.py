"""Remove a tangent only with an exact retained-row certificate."""
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from time import perf_counter
import json
import numpy as np
from structure import read
t=perf_counter()
h,lp,rows,groups=read(False)
rl,ru=lp.row_lower_,lp.row_upper_
cl,cu=lp.col_lower_,lp.col_upper_
removed={}
eligible=0
count_epi={}
margin_hist=[]
for e,rs in groups.items():
    blocks=defaultdict(list)
    for j in rs:
        row=dict(rows[j])
        if row.pop(e)!=1 or not np.isfinite(rl[j]) or np.isfinite(ru[j]):
            continue
        sup=tuple(row)
        if len(sup)>2 or any(not np.isfinite(cl[c]) or not np.isfinite(cu[c]) for c in sup):
            continue
        blocks[sup].append((j,*[-row[c] for c in sup],rl[j]))
    n0=len(removed)
    for sup,ls in blocks.items():
        eligible+=len(ls)
        d=len(sup)
        corners=list(product(*[(cl[c],cu[c]) for c in sup]))
        cf=np.asarray([list(c)+[1] for c in corners])
        exact_corners=[tuple(Fraction(float(x)) for x in c) for c in cf]
        A=np.asarray([r[1:] for r in ls])
        vals=A@cf.T
        ref=np.full(len(corners),cl[e])
        kept=[]
        for ii in np.argsort(-vals.mean(axis=1),kind="stable"):
            r=ls[ii]; j=r[0]
            er=tuple(Fraction(float(x)) for x in r[1:])
            def cert(w):
                diff=tuple(i-jj for i,jj in zip(w,er))
                return min(sum(x*y for x,y in zip(vv,diff)) for vv in exact_corners)
            if np.all(ref>=vals[ii]):
                worst=cert((Fraction(0),)*d+(Fraction(float(cl[e])),))
                if worst>=0:
                    removed[j]=["column lower",e,str(worst)]
                    margin_hist.append(float(worst))
                    continue
            witnesses=[k for k in kept if np.all(vals[k]>=vals[ii])]
            verified=False
            for k in witnesses:
                worst=cert(tuple(Fraction(float(x)) for x in ls[k][1:]))
                if worst>=0:
                    removed[j]=["retained row",ls[k][0],str(worst)]
                    margin_hist.append(float(worst))
                    verified=True
                    break
            if not verified:kept.append(ii)
    count_epi[lp.col_names_[e]]=len(removed)-n0
assert all((typ!="retained row" or row not in removed) for typ,row,margin in removed.values())
Path("certificates.json").write_text(json.dumps(removed,sort_keys=True,indent=2))
print("eligible",eligible,"removed",len(removed),"total",lp.num_row_, "seconds",perf_counter()-t)
print("removed per family",count_epi)
print("witness type",Counter(v[0] for v in removed.values()))
print("min/max margin",min(margin_hist,default=None),max(margin_hist,default=None))
