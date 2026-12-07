"""Replace only Optuna's guarded unconstrained three-objective rank call in a replay."""
import contextlib
import json
import optuna
import numpy as np
from optuna.samplers.nsgaii import _elite_population_selection_strategy as es
from replay import epa,llm,native,sampletime,moocore

keep=es._fast_non_domination_rank
calls=0

def alt(mode):
    def r(x,*,penalty=None,n_below=None):
        global calls
        if (penalty is not None or n_below is not None or x.ndim!=2
            or x.shape[1]!=3 or len(x)<128 or not np.isfinite(x).all()):
            return keep(x,penalty=penalty,n_below=n_below)
        calls+=1
        return native(x) if mode=='sweep' else moocore.pareto_rank(x)
    return r

@contextlib.contextmanager
def register(y):
    es._fast_non_domination_rank=y
    try:yield
    finally:es._fast_non_domination_rank=keep

def groups(x):
    ts=[]
    for i,(a,b,c) in enumerate(x):
        t=optuna.trial.create_trial(values=[float(a),float(-b),float(c)])
        t.number=i
        ts.append(t)
    return ts

def survive(label,x):
    study=optuna.create_study(directions=['minimize','maximize','minimize'])
    pop=groups(x)
    for k in (128,len(pop)//2):
        sel=es.NSGAIIElitePopulationSelectionStrategy(population_size=k)
        out={};timings={}
        for n,backend in [('stock',keep),('moocore',alt('moocore')),('sweep',alt('sweep'))]:
            with register(backend):
                timings[n],out[n]=sampletime(lambda:tuple(t.number for t in sel(study,pop)),5)
        assert out['stock']==out['moocore']==out['sweep'],(label,k)
        print(json.dumps(dict(table=label,rows=len(x),survivors=k,ms=timings,all_exact=True)),flush=True)

def simulation(backend):
    study=optuna.create_study(directions=['minimize']*3,sampler=optuna.samplers.NSGAIISampler(population_size=128,seed=233))
    def objective(t):
        a=t.suggest_int('a',0,31);b=t.suggest_int('b',0,31);c=t.suggest_int('c',0,31)
        return a,c+abs(a-17),(a-b)**2+abs(c-13)
    with register(backend):
        study.optimize(objective,n_trials=420,show_progress_bar=False)
    return [(t.params,t.values,t.system_attrs) for t in study.trials]

if __name__=='__main__':
    optuna.logging.set_verbosity(optuna.logging.WARNING)
    for data in [np.array([[0.,1.,2.],[2.,3.,0.],[1.,2.,0.]]),
                 np.tile(np.array([[1.,2.,np.inf],[2.,3.,4.]]),(100,1))]:
        np.testing.assert_array_equal(alt('sweep')(data),keep(data))
    data=np.tile(np.array([[0.,1.,2.],[2.,3.,0.],[1.,2.,0.]]),(70,1))
    for k in [3,130]:
        np.testing.assert_array_equal(alt('sweep')(data,n_below=k),keep(data,n_below=k))
    penalty=np.array(([0.,1.,np.inf]*70))
    np.testing.assert_array_equal(alt('sweep')(data,penalty=penalty),keep(data,penalty=penalty))
    survive('Hugging Face table',llm())
    survive('EPA table',epa())
    before=calls
    assert simulation(keep)==simulation(alt('sweep'))
    assert calls>before
    print(f'Fixed-seed full 420-trial simulation: identical proposed parameters, values and generation metadata; used native rank {calls-before} times.',flush=True)
