import numpy as np
from scipy import sparse as sp
from sklearn import config_context
from sklearn.metrics import silhouette_samples
from sklearn.metrics.cluster import _unsupervised
from sklearn.metrics.pairwise import pairwise_distances_chunked
from diagonal_fix import load
from unittest.mock import patch
m=load()
X=sp.csr_matrix([[0.,0.],[1.,0.],[2.,0.],[0.,1.],[0.,2.],[0.,3.]])
y=[0,0,0,1,1,1]
v= silhouette_samples(X,y,metric='cosine')
small= silhouette_samples(X,y,metric='cosine',working_memory=.00010)
assert v[0]==0 and np.isclose(small[0],-1/3)
with patch.object(_unsupervised,'pairwise_distances_chunked',m.pairwise_distances_chunked):
    fix= silhouette_samples(X,y,metric='cosine',working_memory=.00010)
np.testing.assert_allclose(v,fix,rtol=0,atol=1e-12)
print('six rows, zero row silhouette, unchunked / stock chunked / fixed chunked:',
      v[0],small[0],fix[0],flush=True)
rng=np.random.default_rng(295)
tests=0
for container in (np.asarray,sp.csr_matrix,sp.csr_array,sp.csc_matrix):
    for dt in [np.float32,np.float64]:
        for jobs in [1,2]:
            for rows in [7,12,19]:
                A=rng.integers(0,4,size=(rows,5)).astype(dt)
                A[[0,3]]=0
                A=container(A)
                for compare in [None,A,A.copy(),container(rng.normal(size=(rows,5)).astype(dt))]:
                    cfg=dict(metric='cosine',working_memory=.00025,n_jobs=jobs)
                    D=np.concatenate(list(m.pairwise_distances_chunked(A,compare,**cfg)))
                    stock=np.concatenate(list(pairwise_distances_chunked(A,compare,**cfg)))
                    if compare is None or compare is A:
                        assert np.all(D.diagonal()==0)
                        np.fill_diagonal(stock,0)
                    np.testing.assert_array_equal(D,stock)
                    tests+=1
print(tests,'compatibility cases: preserved every off-diagonal and every cross-input distance',flush=True)
