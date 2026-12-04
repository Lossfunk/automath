import json, sys, time
import numpy as np
from replay import data, average_precision_score as AP, interval, Plan
def compatible(y,a,b,nb,seed,linear):
    pa,pb=Plan(y,a),Plan(y,b)
    j=pa.jack(linear)-pb.jack(linear)
    pa.close();pb.close()
    n=len(y);rng=np.random.default_rng(seed)
    obs=AP(y,a)-AP(y,b)
    out=np.empty(nb)
    for k in range(0,nb,32):
        draws=rng.integers(0,n,size=(min(32,nb-k),n),dtype=np.int64)
        for i,ix in enumerate(draws):
            out[k+i]=AP(y[ix],a[ix])-AP(y[ix],b[ix])
    return j,out,obs,interval(j,out,obs)

def main():
    seeds={('APSFailure',('CatBoost','LightGBM')):71033,
           ('Run_or_walk_information',('CatBoost','LightGBM')):71034,
           ('APSFailure',('RandomForest','ExtraTrees')):71035}
    with open('timing.jsonl') as file:
        prior=[json.loads(s) for s in file if s.startswith('{')]
    for case,models in seeds:
        status=next(t for t in prior if t['case']==case and tuple(t['models'])==models and 'stock_ms'in t)
        x=data(case,models)
        times=[];j=None
        for mode in (True,False):
            logs=[]
            for _ in range(3):
                t=time.perf_counter()
                got=compatible(*x,999,seeds[case,models],mode)
                logs.append(1000*(time.perf_counter()-t))
            times.append(float(np.median(logs)))
            assert np.allclose(got[3][0],status['scipy_ci'],atol=2e-12,rtol=0)
        print(json.dumps(dict(case=case,models=models,stock_observed_and_bootstrap_ms_fast_then_sort_once=times,counts=got[3][1],ci=got[3][0].tolist())),flush=True)
if __name__=='__main__':main()
