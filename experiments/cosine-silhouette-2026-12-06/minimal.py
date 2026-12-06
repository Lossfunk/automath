from scipy.sparse import csr_matrix
from sklearn.metrics import silhouette_samples

X = csr_matrix([[0., 0.], [1., 0.], [2., 0.], [0., 1.], [0., 2.], [0., 3.]])
labels = [0, 0, 0, 1, 1, 1]
for memory in (10, .00010):
    print(memory, silhouette_samples(X, labels, metric="cosine", working_memory=memory)[0])
