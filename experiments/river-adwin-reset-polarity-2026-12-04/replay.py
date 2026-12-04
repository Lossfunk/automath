"""River 0.27.0 ADWINBagging: controlled reset checks and ordered Elec2 replay."""
from __future__ import annotations
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
import difflib
import inspect
import json
from pathlib import Path
import textwrap
import zipfile

import river
from river import base, ensemble, linear_model, preprocessing, tree

assert river.__version__ == "0.27.0"
Stock = ensemble.ADWINBaggingClassifier
source = textwrap.dedent(inspect.getsource(Stock.learn_one))
replacements = (
    (".estimation > error_estimation", ".estimation < error_estimation"),
    ("max_error_idx = max(", "max_error_idx = min("),
)
correct = source
for old, new in replacements:
    assert correct.count(old) == 1, old
    correct = correct.replace(old, new)
# Execute the pinned, inspected public method with only the two checked substitutions.
# Keep River's module bindings (including the actual ADWIN), not a mock implementation.
namespace = {}
exec(compile(correct, "<two-comparison patch to River 0.27.0>", "exec"), Stock.learn_one.__globals__, namespace)
class Corrected(Stock):
    learn_one = namespace["learn_one"]

class FixedColumn(base.Classifier):
    def __init__(self, col=0):
        self.col = col
    def learn_one(self, x, y):
        pass
    def predict_one(self, x):
        return x["bits"][self.col]

class ScriptedEstimate:
    def __init__(self, old, next, flagged):
        self.estimation, self.next, self.flagged = old, next, flagged
        self.drift_detected = False
    def update(self, bit):
        assert bit in (0,1)
        self.estimation, self.drift_detected = self.next, self.flagged

def reset_index(model, old):
    changed = [i for i, (a,b) in enumerate(zip(old,model.models)) if a is not b]
    assert len(changed)<=1
    return changed[0] if changed else None

def scripted():
    examples = {
       "rising_accuracy": ([(.95,.95,False),(.5,.7,True),(.1,.1,False)],0,None),
       "falling_accuracy": ([(.95,.95,False),(.8,.6,True),(.1,.1,False)],None,2),
       "falling_with_tied_worst": ([(.7,.2,True),(.2,.2,False),(.9,.9,False)],None,0),
       "flat_flag_does_not_reset": ([(.7,.7,True),(.2,.2,False),(.9,.9,False)],None,None),
       "unflagged_decrease": ([(.7,.2,False),(.2,.2,False),(.9,.9,False)],None,None),
       "rising_with_tied_best": ([(.6,.9,True),(.9,.9,False),(.2,.2,False)],0,None),
    }
    output={}
    for name,(values,a,b) in examples.items():
        output[name]={"inputs":values}
        for label,cls,expected in (("stock",Stock,a),("corrected",Corrected,b)):
            model=cls(FixedColumn(),n_models=3,seed=9)
            model._drift_detectors=[ScriptedEstimate(*x) for x in values]
            old=tuple(model.models)
            model.learn_one({"bits":[True,True,False]},True)
            got=reset_index(model,old)
            assert got==expected,(name,label,got,expected)
            output[name][label]=got
    return output

def real_detector():
    # Periodic rates suppress sampling noise: members 0 and 2 stay at 95% and 5%.
    # Only member 1 changes. Stop at the first replacement to preserve exogenous bits.
    out={}
    for direction,(before,after) in {"improve": (2,16), "decline": (16,2),"steady":(16,16)}.items():
        out[direction]={}
        for label,cls in (("stock",Stock),("corrected",Corrected)):
            model=cls(FixedColumn(),n_models=3,seed=9)
            for j in range(3): model.models[j]=FixedColumn(j)
            result=None
            detected=[]
            for t in range(1,4097):
                m=(t-1)%20
                x={"bits":[m<19,m<(before if t<=2048 else after),m<1]}
                old=tuple(model.models)
                prev=tuple(model._drift_detectors)
                oldmean=[d.estimation for d in prev]
                model.learn_one(x,True)
                flagged=[(i,oldmean[i],d.estimation) for i,d in enumerate(prev) if d.drift_detected]
                if flagged: detected.append(dict(t=t,flagged=flagged))
                j=reset_index(model,old)
                if j is not None:
                    result=dict(t=t,index=j,accuracy=[d.estimation for d in prev],flagged=flagged)
                    break
            out[direction][label]=dict(first_reset=result,detected=detected)
    assert out["improve"]["stock"]["first_reset"]["index"]==0
    assert out["improve"]["corrected"]["first_reset"] is None
    assert out["decline"]["stock"]["first_reset"] is None
    assert out["decline"]["corrected"]["first_reset"]["index"]==2
    assert all(v["first_reset"] is None for v in out["steady"].values())
    return out

def electricity():
    with zipfile.ZipFile("electricity.zip") as z:
        raw=z.read("electricity.csv").decode("utf-8")
    data=[]
    for row in csv.DictReader(raw.splitlines()):
        y=row.pop("class")=="UP"
        x={k:(int(v) if k=="day" else float(v)) for k,v in row.items()}
        assert len(x)==8
        data.append((x,y))
    assert len(data)==45312, len(data)
    return data

def trial(job):
    learner,seed,mode=job
    cls={"stock":Stock,"corrected":Corrected,"no_reset":ensemble.BaggingClassifier}[mode]
    learner_cls={"logistic":lambda: preprocessing.StandardScaler()|linear_model.LogisticRegression(),
                 "tree":lambda: tree.HoeffdingTreeClassifier()}[learner]()
    est=cls(learner_cls,n_models=5,seed=seed)
    blocks=[]
    resets=[]
    hits=acc0=0
    for t,(x,y) in enumerate(electricity(),1):
        hit=int(est.predict_one(x)==y)
        hits+=hit
        acc0+=hit
        old=tuple(est.models) if mode!="no_reset" else ()
        est.learn_one(x,y)
        if mode!="no_reset":
            j=reset_index(est,old)
            if j is not None:
                resets.append([t,j])
        if t%1024==0:
            blocks.append([t,1024,acc0]); acc0=0
    blocks.append([t,t%1024,acc0])
    return dict(learner=learner,seed=seed,mode=mode,n=t,hits=hits,accuracy=hits/t,
                reset_count=len(resets),resets=resets,blocks=blocks)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("stage",choices=["controls","elec2","patch"])
    p.add_argument("--workers",type=int,default=6)
    a=p.parse_args()
    if a.stage=="patch":
        d=difflib.unified_diff(source.splitlines(True),correct.splitlines(True),
                               fromfile="River 0.27.0 shipped learn_one (dedented)",
                               tofile="local corrected learn_one (dedented)")
        print("".join(d),end="")
    elif a.stage=="controls":
        print(json.dumps(dict(scripted=scripted(),real_detector=real_detector()),indent=2))
    else:
        jobs=[(learner,seed,mode) for learner in ("tree","logistic") for seed in range(6)
              for mode in ("stock","corrected","no_reset")]
        with ProcessPoolExecutor(a.workers) as pool:
            for row in pool.map(trial,jobs):
                print(json.dumps(row,separators=(",",":")),flush=True)
if __name__=="__main__":
    main()
