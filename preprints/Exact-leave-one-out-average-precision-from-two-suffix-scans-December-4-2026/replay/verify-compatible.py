import importlib.util
import numpy as np
from replay import data, scipy_bootstrap, average_precision_score as AP
spe=importlib.util.spec_from_file_location("ap_stock", "stock-compatible.py")
mod=importlib.util.module_from_spec(spe);spe.loader.exec_module(mod)
for i,(case,models) in enumerate([
     ("APSFailure",("CatBoost","LightGBM")),
     ("Run_or_walk_information",("CatBoost","LightGBM")),
     ("APSFailure",("RandomForest","ExtraTrees"))]):
    xx=data(case,models);seed=71033+i
    ref=scipy_bootstrap(xx,lambda y,a,b: AP(y,a)-AP(y,b),paired=True,
         vectorized=False,rng=np.random.default_rng(seed),n_resamples=999,
         batch=32,method="percentile").bootstrap_distribution
    _,out,_,_=mod.compatible(*xx,999,seed,True)
    assert np.array_equal(out,ref)
    print(case,models,"all 999 stock bootstrap scores identical",flush=True)
