"""Run the unreduced model and save the best original incumbent by the cutoff."""
import sys,time,numpy as np,highspy as hs
h=hs.Highs()
for k,v in (("time_limit",24.),("output_flag",True),("threads",8),("random_seed",int(sys.argv[1])),("mip_allow_restart",False),("mip_rel_gap",1e-6)):
    assert h.setOptionValue(k,v)==hs.HighsStatus.kOk
assert h.readModel("master.mps.gz")==hs.HighsStatus.kOk
lp=h.getLp()
cost=lp.col_cost_
t=time.monotonic()
best=np.inf
def incumbent(ev):
    global best
    x=np.copy(ev.data_out.mip_solution)
    o=float(cost@x+lp.offset_)
    if time.monotonic()-t<=24 and o<best:
        best=o
        np.save(sys.argv[2],x)
        print("STOCK INCUMBENT",o,"after",time.monotonic()-t,flush=True)
h.cbMipImprovingSolution += incumbent
t=time.monotonic()
h.run()
print("STOCK STATUS",h.modelStatusToString(h.getModelStatus()),"wall",time.monotonic()-t,flush=True)
