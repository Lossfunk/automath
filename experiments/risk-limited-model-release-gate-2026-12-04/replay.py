import json
import argparse
from pathlib import Path
from math import ceil,exp
import numpy as np
from gate import gate,cp,log_ratio

def setup(f):
    raw=np.load("panel.npz")
    y,base,calls=[raw[f+"_"+k] for k in ("gold","base","calls")]
    return y,base,calls

def looks(N,cap):
    n=min(12,cap)
    seq=[]
    while n<cap:
        seq.append(n)
        n=min(cap,max(n+1,ceil(n*1.17)))
    return seq+[cap]

def replicate(y,base,cost,thresholds,method,seed,requested_cap):
    N_total=len(y)
    active=base<=94   # impossible gains are exactly known, for all methods.
    if method in ("pooled","pooled-spending"):
        strata=np.zeros_like(base)
    else:
        strata=np.digitize(base,[25,50,75])
    rng=np.random.default_rng(seed)
    groups=[rng.permutation(np.flatnonzero(active & (strata==h))) for h in np.unique(strata[active])]
    N=np.array([len(g) for g in groups],dtype=np.int64)
    n=np.zeros(len(N),np.int64);s=n.copy()
    spent=np.zeros(len(N),np.int64)
    tasks=0
    cap=min(requested_cap,int(N.sum()))
    ll=looks(int(N.sum()),cap)
    values={}
    for point in ll:
        while tasks<point:
            if len(N)>1 and method=="neyman":
                p=(s+0.5)/(n+1.)
                # Gold reads observed so far; nominal cost prior before data.
                average=(spent+5*55)/(n+5.)
                a = N*np.sqrt(p*(1-p)/average)
                tgt=(tasks+1)*(a/a.sum())
                j=int(np.argmax(np.where(n<N,tgt-n,-np.inf)))
            else:
                tgt=(tasks+1)*N/N.sum()
                j=int(np.argmax(np.where(n<N,tgt-n,-np.inf)))
            k=groups[j][n[j]]
            n[j]+=1;s[j]+=y[k];spent[j]+=cost[k]
            tasks+=1
        for name,k in thresholds.items():
            if name in values: continue
            if method=="pooled-spending":
                decide=lambda a,T: cp(int(N[0]),int(n[0]),int(a[0]),T,len(ll))
            else:
                decide=lambda a,T: gate(N,n,a,T)
            if decide(s,k-1):answer="pass"
            elif decide(n-s,int(N.sum())-k):answer="fail"
            else:continue
            values[name]=dict(decision=answer, reads=int(spent.sum()), gold_tasks=tasks)
        if len(values)==len(thresholds):break
    for name in thresholds:
        if name not in values:
            values[name]=dict(decision="abstain",reads=int(spent.sum()),gold_tasks=tasks)
    return values

if __name__=="__main__":
    P=argparse.ArgumentParser();P.add_argument("--seeds",type=int,default=40)
    P.add_argument("--cap",type=int,default=2400)
    P.add_argument("--family",choices=["llama","gemma","both"],default="both")
    P.add_argument("--offset",type=int,default=0)
    a=P.parse_args()
    out={}
    for f in ("llama","gemma") if a.family=="both" else [a.family]:
        y,b,c=setup(f);N=len(y)
        gold=int(y.sum())
        T={str(q): (q*N+99)//100 for q in (15,20,25,30,35,40,45,50)}
        # Secondary local stress, constructed around the truth, not a proposed real gate.
        T.update({f"local_{i:+}":gold+(i*N+199)//200 for i in (-2,-1,0,1,2)})
        details=[]
        for seed in range(a.offset,a.offset+a.seeds):
            row={}
            for m in ("pooled","pooled-spending","proportional","neyman"):
                res=replicate(y,b,c,T,m,20261204+seed,a.cap)
                row[m]=res
            details.append(row)
        out[f]=dict(total=N,gold=gold,sum_all_reads=int(c.sum()),impossible=int((b>94).sum()),
             bins=[dict(n=int((np.digitize(b,[25,50,75])==i).sum()),
                  gold=int(y[(np.digitize(b,[25,50,75])==i)].sum())) for i in range(4)],
             thresholds=T,details=details)
    print(json.dumps(out))
