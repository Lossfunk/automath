"""Native aeon replay plus exact integer sign-tail control."""
import csv
from fractions import Fraction
import hashlib
import itertools
from pathlib import Path
import aeon
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import scipy
from scipy.stats import rankdata
import statsmodels
from statsmodels.stats.multitest import multipletests
from aeon.benchmarking.stats import check_friedman
from aeon.visualisation import plot_critical_difference, plot_significance
from aeon.visualisation.results._critical_difference import _compute_adjusted_alpha, _build_cliques

def exact(d, double=False):
    d = d[d != 0]
    ranks = np.rint(2 * rankdata(abs(d))).astype(int)
    obs = sum(ranks[d > 0])
    n = int(ranks.sum())
    dp = [1] + [0]*n
    used = 0
    for w in ranks:
        for a in range(used,-1,-1): dp[a+w] += dp[a]
        used += w
    den = 2**len(d)
    assert sum(dp)==den
    high = Fraction(sum(dp[obs:]),den)
    return min(1,2*min(Fraction(sum(dp[:obs+1]),den),high)) if double else high

def order(scores, labels):
    ranks = rankdata(-scores,axis=1)
    idx = np.argsort(ranks.mean(axis=0))
    return [labels[i] for i in idx], scores[:,idx], check_friedman(ranks)

def audit(name,scores,labels,level):
    k=len(labels)
    names, es, gate=order(scores,labels)
    assert gate < level
    i,j = np.triu_indices(k,1)
    exact1=[exact(es[:,a]-es[:,b]) for a,b in zip(i,j)]
    exact2=[exact(es[:,a]-es[:,b],True) for a,b in zip(i,j)]
    panels=[]
    for plot in (plot_critical_difference,plot_significance):
        fig,ax,raw=plot(scores,labels,alpha=level,correction="holm",return_p_values=True)
        fig.canvas.draw()
        plt.close(fig)
        panels.append(raw)
    np.testing.assert_array_equal(*panels)
    raw=panels[0]
    assert raw.shape==(k,k)
    mask=raw[i,j]<=_compute_adjusted_alpha(level,k,"holm")
    holm=multipletests(raw[i,j],alpha=level,method="holm")[0]
    ef=np.array([p<=Fraction(str(level))/(k-1) for p in exact1])
    eh=multipletests(np.array(exact1,dtype=float),alpha=level,method="holm")[0]
    e2h=multipletests(np.array(exact2,dtype=float),alpha=level,method="holm")[0]
    def cliques(rejected):
        matrix=raw>_compute_adjusted_alpha(level,k,"holm")
        matrix[i,j]=~rejected
        return [[str(q) for q in np.array(names)[x.astype(bool)]] for x in _build_cliques(matrix)]
    print(name,scores.shape,'alpha',level,'gate',gate)
    print('native fixed/Holm',mask.sum(),holm.sum(),'exact one-sided fixed/Holm',ef.sum(),eh.sum(),
          'exact two-sided Holm',e2h.sum())
    print('common changed pairs',sum((mask!=holm)&(ef!=eh)))
    print('cliques from same builder: stock',cliques(mask),'vs Holm',cliques(holm))
    if name=='fixture': assert (mask.sum(),holm.sum())==(6,0) and all(p==Fraction(1,64) for p in exact1)
    if name=='multiverse' and level==.05: assert (mask.sum(),holm.sum(),sum((mask!=holm)&(ef!=eh)))==(52,37,15)
    for t,(a,b) in enumerate(zip(i,j)):
        if mask[t]!=holm[t]:
            print('changed pair',names[a],names[b],raw[a,b],float(exact1[t]))
    return (int(mask.sum()),int(holm.sum()))

def partial_null():
    perms=list(itertools.permutations([2,3,4]))
    count=0; minimum=100.
    for rows in itertools.product(perms,repeat=6):
        sums=[sum(col) for col in zip(*rows)]
        minimum=min(minimum,(36+sum(s*s for s in sums))/10-90)
        count+=any(all(r[a]<r[b] for r in rows) or all(r[a]>r[b] for r in rows)
                   for a,b in [(0,1),(0,2),(1,2)])
    assert count==3990
    print('partial-null enumeration',count,'/',6**6,'minimum Friedman Q',minimum)

if __name__=="__main__":
    print(aeon.__version__,scipy.__version__,statsmodels.__version__,np.__version__,matplotlib.__version__)
    print("CSV SHA256",hashlib.sha256(Path("accuracy_mean.csv").read_bytes()).hexdigest())
    audit("fixture",np.outer(np.arange(1,7),[4,3,2,1])/32.,list("ABCD"),.05)
    with open("accuracy_mean.csv",newline="") as f:
        reader=csv.reader(f)
        labels=next(reader)[1:]
        scores=np.array([r[1:] for r in reader],dtype=float)
    assert scores.shape==(71,17) and np.isfinite(scores).all()
    audit("multiverse",scores,labels,.05)
    audit("multiverse",scores,labels,.10)
    partial_null()
