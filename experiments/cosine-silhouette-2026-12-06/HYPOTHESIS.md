Exact sparse cosine silhouette on the documented scikit-learn 20 Newsgroups
text-clustering example. Hypothesis: summarize each cluster once using sums of
unit rows, so each row needs comparisons to the cluster summaries, not all
documents. Strong comparator is the same Spark-style identity with dense
centroids, not just sklearn's pairwise metric. For high-dimensional sparse
workloads, hold both observations and cluster summaries sparse and compute
in blocks. Evaluate full unmodified documentation workflow with cosine selected
explicitly (not the default Euclidean silhouette), and stress zero/singleton and
roundoff near zero distances. No claim of first discovering Spark's identity.
