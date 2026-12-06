from pathlib import Path
import sys
import json
from time import perf_counter
import numpy as np
import highspy as hs
from structure import read

h,lp,rows,groups=read(False)
rl,ru=lp.row_lower_,lp.row_upper_
lb,ub,cost=lp.col_lower_,lp.col_upper_,lp.col_cost_
keep=set()
cert_remove=set()
for e,js in groups.items():
    # Every appearance of e must be in its own simple positive lower bound.
    v=lp.a_matrix_
    a=v.start_
    assert len(js)==a[e+1]-a[e]
    assert np.isfinite(lb[e]) and not np.isfinite(ub[e]) and cost[e]>0
    rs=[]
    for j in js:
        row=dict(rows[j])
        assert row.pop(e)==1 and np.isfinite(rl[j]) and not np.isfinite(ru[j])
        if not row:
            keep.add(j)
        else:
            rs.append(j)
    if len(rs)>12:
        k={rs[i] for i in np.linspace(0,len(rs)-1,12,dtype=int)}
        keep|=k
        cert_remove|=set(rs)-k
print("retained tangent/constant rows",len(keep),"relaxed rows",len(cert_remove),flush=True)
Path("relaxed-rows.json").write_text(json.dumps(sorted(cert_remove)))
n=len(cert_remove)
assert h.deleteRows(n,np.array(sorted(cert_remove),dtype=np.int32))==hs.HighsStatus.kOk
for k,v in (("time_limit",float(sys.argv[1]) if len(sys.argv)>1 else 30.),("output_flag",True),("threads",8),("random_seed",int(sys.argv[2]) if len(sys.argv)>2 else 0),("mip_allow_restart",False),("mip_rel_gap",1e-6)):
    assert h.setOptionValue(k,v)==hs.HighsStatus.kOk

timestamp=perf_counter()
best=np.inf
def cb(ev):
    global best
    if perf_counter()-timestamp>30.:return
    x=np.copy(ev.data_out.mip_solution)
    raw=float(cost@x + lp.offset_)
    for e,rs in groups.items():
        x[e]=max(x[e],lb[e],max(rl[j]-sum(v*x[c] for c,v in rows[j] if c!=e) for j in rs))
    obj=float(cost@x+lp.offset_)
    if obj<best:
        best=obj
        np.save(sys.argv[3] if len(sys.argv)>3 else "repaired-best.npy",x)
        print("REPAIRED",perf_counter()-timestamp,"relaxed objective",raw,"repaired",obj,flush=True)
h.cbMipImprovingSolution += cb
timestamp=perf_counter(); h.run()
q=h.getInfo()
print("RELAX RESULT", json.dumps({"wall":perf_counter()-timestamp,"objective":q.objective_function_value,"dual_bound":q.mip_dual_bound,"status":h.modelStatusToString(h.getModelStatus())}))
