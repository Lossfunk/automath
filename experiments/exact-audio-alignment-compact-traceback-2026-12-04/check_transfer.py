"""A worked counterexample to identifying a timing map by DTW score alone."""
import numpy as np
from holdout import transfer
from replay import path_score
a=np.zeros((3,12),np.uint8)
p=np.array([(0,0),(1,1),(2,2)])
q=np.array([(0,0),(1,0),(1,1),(2,2)])
assert path_score(a,a,p)==path_score(a,a,q)==0
t=np.array([.050])
u=transfer(p,0,3,.05,.05,t)[0]
v=transfer(q,0,3,.05,.05,t)[0]
assert abs(u-.05)<1e-12 and abs(v-.025)<1e-12
print(f"Same optimal DTW cost 0. Transferred time: {u*1000:.0f} vs {v*1000:.0f} ms.")
