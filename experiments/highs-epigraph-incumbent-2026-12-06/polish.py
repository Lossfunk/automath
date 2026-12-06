"""Optimize the full continuous subproblem with the repaired incumbent's integers fixed."""
from pathlib import Path
from time import perf_counter
import sys
import highspy as hs
import numpy as np
start=perf_counter()
h=hs.Highs()
h.setOptionValue("output_flag",False)
h.setOptionValue("threads",1)
h.setOptionValue("time_limit",float(sys.argv[3]) if len(sys.argv)>3 else 8.)
assert h.readModel("master.mps.gz")==hs.HighsStatus.kOk
lp=h.getLp()
x=np.load(sys.argv[1])
index=np.array([i for i,t in enumerate(lp.integrality_) if t==hs.HighsVarType.kInteger],dtype=np.int32)
z=np.rint(x[index]);assert np.max(np.abs(x[index]-z))<=1e-6
assert h.changeColsBounds(len(index),index,z,z)==hs.HighsStatus.kOk
h.run()
assert h.getSolution().value_valid
y=np.array(h.getSolution().col_value)
np.save(sys.argv[2],y)
print("Polished full model",h.modelStatusToString(h.getModelStatus()),"candidate objective",h.getInfo().objective_function_value,"wall seconds",perf_counter()-start)
