#!/usr/bin/env python3
"""Historical GSM-Plus paired-outcome analysis with exact version/grade checks."""
import argparse,json,hashlib
from pathlib import Path
from fractions import Fraction as F
from replay import summarize
VERSION="c4c8e3e9ec2cf2f24b54e0021608e6be73df07b7"
BLOBS={"results_metamath_13b.json":"29d83942789195cfcc56f7063b3abf2b64b5d833",
       "results_metamath_70b.json":"ad187df04c505838afadfc61014517641fd90cdb",
       "dataset_run_snapshot.json":"e164e226c0e7bc89a9aaccdbaadc1d80a1c44186"}
def load(root,name):
    b=(root/name).read_bytes()
    assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==BLOBS[name]
    return json.loads(b)
def typer(t):
    return t.replace("distractor insertion","distraction insertion")
def qkey(result):
    x=result["input"].split("\n\n### Instruction:\n",1)[1].rsplit("\n\n### Response:",1)[0].strip()
    return (typer(result["type"]),x)
def main(root):
    bench=load(root,"dataset_run_snapshot.json")
    A=load(root,"results_metamath_13b.json")
    B=load(root,"results_metamath_70b.json")
    assert len(A)==len(B)==len(bench)*8==10552
    mapping={}
    for i, row in enumerate(bench.values()):
        assert len(row["perturbation_questions"])==8
        for t,obj in row["perturbation_questions"].items():
            key=(typer(t),obj["question"].strip())
            assert key not in mapping
            mapping[key]=(i,str(obj["answer"]).strip())
    runs=[]
    kinds=set(x["type"] for x in A[:8])
    assert len(kinds)==8
    assert len(set(qkey(x) for x in A))==len(A)
    for j in range(0,len(A),8):
        i=j//8
        assert {x["type"] for x in A[j:j+8]}==kinds
        group=[]
        supported=[]
        for a,b in zip(A[j:j+8],B[j:j+8]):
            assert a["input"]==b["input"] and a["type"]==b["type"]
            key=qkey(a)
            found=mapping.get(key)
            if found is not None:
                assert found[0]==i
                supported.append(key)
            assert type(a["result"]) is type(b["result"]) is bool
            gA,gB=[str(z["answer"]).strip() for z in (a,b)]
            group.append((dict(task_id=str(i),scenario_id=key[0],a=int(b["result"]),b=int(a["result"])),gA==gB,
                          found is not None and found[1]==gA==gB))
        assert len(supported)>=4
        runs.append(group)
    for name,rows in {
        "exact_prompt_type_and_reference_gold":[row for g in runs for row,same,strict in g if strict],
        "exact_reference_and_complete_tasks":[row for g in runs if all(z[2] for z in g) for row,same,strict in g],
        "same_archived_gold":[row for g in runs for row,same,strict in g if same],
        "all_archived_verdicts_caution_mixed_gold":[row for g in runs for row,same,strict in g],
    }.items():
        # Reject single-scenario remnants rather than evaluating a vacuous comparison.
        counts={}
        for row in rows: counts[row["task_id"]]=counts.get(row["task_id"],0)+1
        eligible=[row for row in rows if counts[row["task_id"]]>=2]
        v=summarize(eligible, tau=F(1,10), delta=F(1,20))
        scalar={key:float(x) if isinstance(x,F) else x for key,x in v.items()}
        scalar.update(gain_relative=float(v["q_difference"]/v["q_unshared"]),
                      rows_dropped_singleton=len(rows)-len(eligible))
        print(name, json.dumps(scalar,sort_keys=True))
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    main(p.parse_args().source)
