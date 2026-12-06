import highspy as hs
import json,sys
from time import perf_counter
from pathlib import Path
import numpy as np
h=hs.Highs()
h.setOptionValue("output_flag",True)
h.setOptionValue("time_limit",30.)
h.setOptionValue("threads",8)
h.setOptionValue("mip_allow_restart",False)
h.setOptionValue("mip_rel_gap",1e-6)
h.setOptionValue("random_seed",int(sys.argv[2]) if len(sys.argv)>2 else 0)
h.readModel("master.mps.gz")
n=0
if sys.argv[1]=="prune":
    ids=sorted(map(int,json.loads(Path("certificates.json").read_text())))
    n=len(ids); assert h.deleteRows(n,np.array(ids,dtype=np.int32))==hs.HighsStatus.kOk
start=perf_counter();s=h.run(); elapsed=perf_counter()-start
q=h.getInfo()
print("RESULT",json.dumps({"mode":sys.argv[1],"removed":n,"result":h.modelStatusToString(h.getModelStatus()),
    "wall":elapsed,"reported":h.getRunTime(),"obj":q.objective_function_value,
    "maxrow":q.max_primal_infeasibility,"bound":q.mip_dual_bound,"nodes":q.mip_node_count,"gap":q.mip_gap}),flush=True)
if h.getSolution().value_valid:
    np.save(sys.argv[1]+"-solution.npy",np.array(h.getSolution().col_value))
