import highspy as hs
import numpy as np
from collections import Counter
def read(verbose=True):
    h=hs.Highs();h.setOptionValue("output_flag",False);assert h.readModel("master.mps.gz")==hs.HighsStatus.kOk
    lp=h.getLp(); a=lp.a_matrix_
    print("HiGHS", h.version(), lp.num_row_,lp.num_col_,len(a.value_),"matrix format",a.format_)
    rows=[[] for _ in range(lp.num_row_)]
    assert a.format_==hs.MatrixFormat.kColwise
    ai,av,ap=a.index_,a.value_,a.start_
    for c in range(lp.num_col_):
        for i in range(ap[c],ap[c+1]):
            rows[ai[i]].append((c,av[i]))
    cand=[i for i,(a,b,c) in enumerate(zip(lp.col_lower_,lp.col_upper_,lp.col_cost_)) if np.isfinite(a) and not np.isfinite(b) and c>0]
    groups={i:[] for i in cand}
    for j,row in enumerate(rows):
        epi=[c for c,v in row if c in groups]
        if len(epi)==1:groups[epi[0]].append(j)
    for c,rs in (groups.items() if verbose else []):
        supports=Counter(tuple(x for x,v in rows[j] if x!=c) for j in rs)
        print(c,lp.col_names_[c],lp.col_lower_[c],lp.col_cost_[c],len(rs),len(supports),sorted(supports.values(),reverse=True)[:12])
        for j in rs[:2]:
            print(lp.row_lower_[j],lp.row_upper_[j],[(lp.col_names_[x],v,lp.col_lower_[x],lp.col_upper_[x]) for x,v in rows[j]])
    return h,lp,rows,groups
if __name__=='__main__':read()
