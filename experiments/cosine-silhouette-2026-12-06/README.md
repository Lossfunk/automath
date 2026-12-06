# Cosine silhouettes without all document pairs

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Applications of the result

We adapted [scikit-learn’s sparse text-clustering example](https://scikit-learn.org/stable/auto_examples/text/plot_document_clustering.html) to score with **cosine** silhouette, not the example’s default Euclidean silhouette. We used the four categories from the example and the full 18,846-document 20 Newsgroups corpus. MiniBatchKMeans always used the same inputs, seed, and labels across the metric variants. The faster version only changed scoring.

| Workload | Corrected pairwise method | Summary method | Comparison |
| --- | ---: | ---: | --- |
| Four categories, 3,387 documents, full vectorize/fit/score | 351 ms | 258 ms | Same assignments and all scores within tolerance |
| 20 categories, 18,846 documents, full vectorize/fit/score | 4.85 s | 1.54 s | Same assignments and all scores within tolerance |
| 20 categories, metric only after fitting | 3.18 s | 60 ms | Same all-document score, not a sample |
| Same documents, 2²¹ hashed features, metric only | 3.40 s | 92 ms | Same fixed labels; no training in the hashed feature space |

The metric ticks normally in seconds for the full pairwise corpus, not for every scikit-learn model; Euclidean silhouette, distance options, signed sparse arrays, small samples and other inputs outside the prototype guard still use the original path. Broad sparse inputs benefit from keeping summary vectors sparse: on the 2²¹-feature replay, separate process runs measured **325 vs 945 MiB** RSS versus a dense implementation of the *same* identity. Below that feature width, dense summaries were faster; the candidate selects a dense summary only if its matrix is no larger than 8 MiB. Stock default pairwise evaluation used roughly 2.6 GiB RSS at full corpus size. A separately coded 256-row cached pairwise comparator can lower that peak to about 377 MiB while keeping corrected results, but took 6.42 s in the pilot. RSS includes process startup, loaded data, and preparation. Timings are warm, one thread, median four interleaved runs for the primary paired comparisons; includes output materialization but excludes initial corpus loading and download. Python 3.12.16, scikit-learn 1.9.1, NumPy 2.5.5, SciPy 1.18.1, AMD EPYC 9V74.

For scale, stock subset scoring took 42 ms at 2,000 sampled documents and 246 ms at 5,000 (10 seeds each). At 5,000, scores ranged from −0.034 to −0.016, vs −0.0422 for the full set. That is expected: the subset changes which documents the scores are averaged against. Full scoring took 60 ms here, so it beat the 5,000-document approximation but not the 2,000-document one.

### Independent reliability finding

For the full corpus, preprocessing left **564 all-zero feature rows**. In unchunked self-comparisons scikit-learn sets self-distance to zero, even for a zero row; all other distances from a zero row are one. Under chunking, the cosine function sees two distinct array objects and does not know which element is the original self-distance. The chunked wrapper restores zero for Euclidean distance but not cosine. Thus **the same six input rows** give a zero row silhouette of **0 or −1/3** according to the memory setting. In the real full replay, stock incorrectly scored each of those 564 rows at about **−0.0001167** instead of zero. That changes the overall mean by about **−0.00000349** on this replay; this is a setting-dependent correctness issue, not evidence that cluster selection changed.

The private [cosine diagonal diff](cosine-diagonal.diff) restores zero only for unary (same input) cosine comparisons, without touching other diagonal entries. It corrects the witness, the 564 document scores, and preserves every off-diagonal and cross-input entry in 192 compatibility checks. This is evidence for the known [#12628](https://github.com/scikit-learn/scikit-learn/issues/12628) and broader already-open [#12635](https://github.com/scikit-learn/scikit-learn/pull/12635), not discovery of the general issue or a competing submission. The scoring speed baseline here is the ordinary pairwise implementation with only that narrow correction, so changing semantics is not counted as a speedup.

### Why it works and what Lean checks

Normalize document vectors. A document’s total cosine dissimilarity to a cluster is the number of documents minus its dot product with the sum of their vectors. Compute each cluster sum once and compare with the cluster sums instead of all pairs. Exclude the observation’s self term from its own cluster and keep singletons at zero. The prototype falls back to pairwise calculations for rows with near-zero scoring denominators. This fallback is empirical guard logic, not a universal IEEE 754 error guarantee. Spark already [documents the cosine summary algorithm](https://spark.apache.org/docs/4.1.3/api/java/org/apache/spark/ml/evaluation/CosineSilhouette.html); our contribution is a sparse scikit-learn replay with a dimension-dependent storage choice and a separate numeric consistency check.

[Cosine.lean](Cosine.lean) verifies five exact-real facts: distributivity of the dot product, summed distances, removal of the self term, the nearest-cluster comparison, and the erroneous −1/n score when a zero row counts itself. Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, all axiom-audited, no `sorryAx`. The proofs do not check SciPy, BLAS or Python. The speed prototype matched the corrected pairwise reference to ordinary float rounding error. 158 small fixtures (266 method checks), 120 release-local dispatch fixtures, and [targeted release tests](suite-results.txt) are archived (50 pairwise, 44 silhouette passed). Both private diffs were checked for applicability against the fetched development source, not run in a development build. The [summary-path diff](local.diff) is not ready to ship; the narrow correctness case is the first one to raise manually, per the [project’s contribution policy](https://scikit-learn.org/stable/developers/contributing.html#automated-contributions-policy). No upstream post was made.

## Reproduce

Unzip [reproduce.zip](reproduce.zip), install `python -m pip install -r requirements.txt`, then run `bash reproduce.sh`. It fetches the checksum-pinned public 20 Newsgroups archive via the same location as scikit-learn. No dataset text is redistributed. For the quickest no-data witness run `python minimal.py`; `python diagonal_checks.py` also checks the local correction. See [paired timing and error measurements](paired.log), [preliminary per-process timings and RSS](metric.log), [compatibility cases](diagonal-checks.log), and [axiom audit](lean-results.txt).
