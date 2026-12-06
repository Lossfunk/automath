"""Exact interval certificate and independent integer-grid sweep on SciFact."""
from collections import defaultdict
from fractions import Fraction
from functools import cmp_to_key
from hashlib import sha1, sha256
from math import log2
from statistics import mean,median
from time import perf_counter
from pathlib import Path
import csv, json
from urllib.request import urlretrieve

PIN="84e2b869a9e917b636c8e1766c815e4902acd13d"
ROOT=f"https://raw.githubusercontent.com/regankight/es-hybrid-retrieval-benchmark/{PIN}/artifacts/release-1/"
HASHES={"manifest.json":"60d1ab7a90758ac968a4ad1f1f13c72e7bb94662",
 "rankings/bm25.json":"ffa356745291e8818a295ff28084c4d14fb6da82",
 "rankings/semantic.json":"16a7034d03e61cc6f6a6f56a3a33a827f611e432",
 "rankings/rrf.json":"19c5117ab4e327ffe1d8ec5fc4b4f7f1c6aea513"}

def load(path):
    f=Path(path).name; p=Path(f)
    if not p.exists():urlretrieve(ROOT+path,p)
    bs=p.read_bytes()
    assert sha1(f"blob {len(bs)}\0".encode()+bs).hexdigest()==HASHES[path],path
    return json.loads(bs)

def make_profiles(a,b):
    d=defaultdict(list)
    for ls in (a,b):
        for i,doc in enumerate(ls,1):
            d[int(doc)].append(i)
    return d

def nd(k, r):
    if len(r)==1:return 1,k+r[0]
    a,b=(k+x for x in r)
    return a+b,a*b

def integer_rank(k,profiles):
    rows=[(doc,*nd(k,r)) for doc,r in profiles.items()]
    def cmp(a,b):
        d=b[1]*a[2]-a[1]*b[2] # larger score first
        return ((d>0)-(d<0)) if d else (a[0]>b[0])-(a[0]<b[0])
    rows.sort(key=cmp_to_key(cmp))
    return [a for a,_,_ in rows]

def verify():
    manifest=load('manifest.json')
    depth=manifest["settings"]["depth"];assert depth==20
    bm,se,es=[load('rankings/'+m+'.json')['queries'] for m in ("bm25","semantic","rrf")]
    assert bm.keys()==se.keys()==es.keys()
    qs=sorted(bm,key=int)
    assert len(qs)==300
    p=Path('test.tsv')
    if not p.exists():urlretrieve('https://huggingface.co/datasets/BeIR/scifact-qrels/raw/main/test.tsv',p)
    assert sha256(p.read_bytes()).hexdigest()=='0864bb985e0ca2367ba217977e72004d549054b2b06666ed9d4825ac7c21284c'
    judgments=defaultdict(dict)
    for r in csv.DictReader(p.open(),delimiter='\t'):
        judgments[r['query-id']][int(r['corpus-id'])]=int(r['score'])
    profiles={q:make_profiles(bm[q]['ranked'],se[q]['ranked']) for q in qs}
    membership=[]; order=[]; ties_archived=0; strict_cut=0; strict_rank=0; score_flips=0; tie_top=0
    ndcg_changed=0; ndcgs=defaultdict(list)
    for q,d in profiles.items():
        L=integer_rank(20,d);R=integer_rank(100,d)
        first, last=L[:10],R[:10]
        states={}; scores={}
        for k in range(20,101):
            v={doc:sum((Fraction(1,k+j) for j in ranks),Fraction(0)) for doc,ranks in d.items()}
            scores[k]=v
            states[k]=sorted(d,key=lambda doc:(-v[doc],doc))
        assert L==states[20] and R==states[100]
        z=states[60][:10]
        same_set=all(set(z)==set(s[:10]) for s in states.values())
        same_order=all(z==s[:10] for s in states.values())
        assert (set(first)==set(last))==same_set
        assert (first==last)==same_order
        if not same_set:membership.append(q)
        if not same_order:order.append(q)
        archive=list(map(int,es[q]['ranked']))
        assert [scores[60][a] for a in archive]==[scores[60][a] for a in states[60][:20]]
        ties_archived+=archive!=states[60][:20]
        strict_cut+=bool(same_set and all(scores[k][ls[9]]>scores[k][ls[10]] for k,ls in [(20,L),(100,R)]))
        strict_rank+=bool(same_order and all(all(scores[k][a]>scores[k][b] for a,b in zip(ls[:10],ls[1:11])) for k,ls in [(20,L),(100,R)]))
        score_flips+=any(any((scores[20][i]-scores[20][j])*(v[i]-v[j])<0 for v in scores.values())
                for m,i in enumerate(z) for j in z[m+1:])
        toppers=[{doc for doc,val in v.items() if val==v[states[k][0]]} for k,v in scores.items()]
        tie_top+=any(s!=toppers[40] for s in toppers)
        rel=judgments[q]; ideal=sorted(rel.values(),reverse=True)[:10]
        idcg=sum((2**n-1)/log2(i+2) for i,n in enumerate(ideal))
        recall=set(); hist=[]
        for k,ls in states.items():
            recall.add(sum(rel.get(h,0)>0 for h in ls[:10]))
            n=sum((2**rel.get(h,0)-1)/log2(i+2) for i,h in enumerate(ls[:10]))/idcg
            hist.append(n)
            ndcgs[k].append(n)
        assert len(recall)==1
        ndcg_changed+=len(set(hist))>1
        if q=="113":
            assert states[33][9]==32463364 and states[34][9]==31890716
            assert scores[33][32463364]>scores[33][31890716] and scores[34][32463364]<scores[34][31890716]
            print("q113 strict tenth-place flip",states[33][9],states[34][9],d[32463364],d[31890716])
    print("exact full sweeps",len(qs),"qrels",sum(map(len,judgments.values())))
    print("rank constant",20,100,"membership changes",len(membership),membership)
    print("ordered changes",len(order),"strict cutoff certificates",strict_cut,"strict ordered+cut certificates",strict_rank)
    print("queries with tied-order divergence from archive",ties_archived,"first-place tie-set changes",tie_top)
    print("top-ten membership-set rank reversals vs c=20",score_flips)
    print("all recall@10 constant; nDCG@10 differences",ndcg_changed, "range", min(map(mean,ndcgs.values())),max(map(mean,ndcgs.values())))
    for settings in ([20,100],range(20,101)):
        times=[]
        for _ in range(7):
            st=perf_counter()
            count=sum(len(integer_rank(k,d)) for d in profiles.values() for k in settings)
            times.append(1000*(perf_counter()-st))
        print("same cached-profile integer fusion kernel",len(settings),"settings",round(median(times),3),"ms",count)
    print("three-retriever control", [str(sum((Fraction(1,k+r) for r in (19,74,21)))-
          sum(Fraction(1,k+r) for r in (36,55,14))) for k in (1,20,100)])
    print("unequal-weight two-retriever control",[str(Fraction(1,k+1)+Fraction(30,k+8)-Fraction(1,k+100)-Fraction(30,k+7)) for k in (1,10,100)])

if __name__=='__main__':verify()
