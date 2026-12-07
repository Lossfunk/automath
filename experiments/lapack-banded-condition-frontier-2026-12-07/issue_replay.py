import json
import numpy as np
from scipy.linalg import cholesky_banded
from replay import abi, cond, measure

# Public SciPy #26988 matrix parameters: seeded upper band, bandwidth 3.
n=64_000
g=np.random.default_rng(0)
ab=g.uniform(.1,1.,(4,n));ab[-1]=4+g.uniform(0,1,n)
ab=np.asfortranarray(ab)
an=ab[-1].copy()
for j in range(1,4):
    an[j:]+=np.abs(ab[-1-j,j:])
    an[:-j]+=np.abs(ab[-1-j,j:])
fac=cholesky_banded(ab)
for name,anorm in [('DPBCON',an.max()),('DTBCON',None)]:
    row={k:measure(lambda:cond(k,fac,a_norm=anorm),3) for k in abi}
    assert len({v.hex() for _,v in row.values()})==1,row
    print(json.dumps(dict(routine=name,n=n,condition_only_ms={k:ms for k,(ms,v) in row.items()},rcond=row['far'][1])),flush=True)
