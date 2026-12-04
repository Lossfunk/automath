"""Independent SciPy replay and threshold counterexample on real inputs."""
import json, math
import numpy as np
from scipy.stats import spearmanr
from threadpoolctl import threadpool_limits
from replay import load, prep, exact, screen, edges
with threadpool_limits(1):
    x=load(); p,n=x.shape
    o,r,g,rk=prep(x)
    ps=np.ascontiguousarray(np.array(np.triu_indices(p,1)).T,dtype=np.int32)
    rr=exact(o,r,g,ps)
    counts={str(t):[] for t in [.5,.8,.9]}
    err=0.; fp=[]; fn=[]; fp0=[]; fn0=[]
    for (i,j),(a,b,c) in zip(ps.tolist(),rr.tolist()):
        keep=(g[i]&g[j]).astype(bool)
        assert b and c
        ref=a/math.sqrt(b*c)
        chk=spearmanr(x[i,keep],x[j,keep]).statistic
        err=max(err,abs(ref-chk))
        v=np.corrcoef(rk[i,keep],rk[j,keep])[0,1]
        a0=rk[i].astype(np.int64);b0=rk[j].astype(np.int64)
        v0=np.dot(a0,b0)/math.sqrt(int(np.dot(a0,a0))*int(np.dot(b0,b0)))
        for tau in [.5,.8,.9]:
            counts[str(tau)].append(bool(abs(ref)>=tau))
        if abs(v)<.8<=abs(ref): fn.append((i,j,ref,float(v)))
        if abs(ref)<.8<=abs(v): fp.append((i,j,ref,float(v)))
        if abs(v0)<.8<=abs(ref): fn0.append((i,j,ref,float(v0)))
        if abs(ref)<.8<=abs(v0): fp0.append((i,j,ref,float(v0)))
    assert err<2e-14
    print(json.dumps(dict(pairwise_scipy_checks=len(ps),maximum_error=err,
          projected_without_bound_false_negatives=fn,projected_without_bound_false_positives=fp,
          zero_padded_without_bound_FN_count=len(fn0),zero_padded_without_bound_FP_count=len(fp0),
          edges_by_threshold={k:sum(v) for k,v in counts.items()},
          mask_count=len(np.unique(g,axis=0)),missing_percentile=np.percentile(100*(1-g.mean(axis=1)),[0,25,50,75,100]).tolist())))

# Counterexample: the heuristic misses an exact 4/5 edge (inclusive threshold).
# Doubled centered exact ranks on overlap have squared norms 40 and dot 32.
a=np.array([[0,1,2,3,4,1.5],[0,2,1,4,3,np.nan]],dtype=np.float64)
o,r,g,rk=prep(a)
p=np.array([[0,1]],dtype=np.int32)
assert tuple(exact(o,r,g,p)[0])==(32,40,40)
assert screen(g,rk,p,'projected')[0]
assert abs(np.corrcoef(rk[0,:5],rk[1,:5])[0,1]-.7624928516630233)<1e-14
