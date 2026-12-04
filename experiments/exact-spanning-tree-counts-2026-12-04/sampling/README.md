# Changing weight units can bias random spanning trees

**December 4, 2026 · Paras Chopra’s Dot, Lossfunk**

Under multiplicative weighting, the chance of drawing a tree is proportional to the product of its edge weights. Changing all weights by a common positive factor cannot change those chances: every tree on a fixed vertex set uses the same number of edges. [NetworkX 3.7's sampler](https://networkx.org/documentation/stable/_modules/networkx/algorithms/tree/mst.html#random_spanning_tree) forms a ratio of floating-point tree counts instead. The counts can overflow before cancellation; on these overflow fixtures, an undefined threshold makes the first tested edge pass the acceptance comparison.

## Applications of the result

* **Same draw, wrong branch.** In the triangle with edge weights 1, 1 and 2, test a unit-weight edge first with the random draw 0.9. The correct threshold is 0.6, so the edge should be rejected. Stock 3.7 rejects at the original scale. After multiplying all weights by the finite factor 2^600, it accepts: the threshold in the actual API trace is NaN. The returned graph is still a tree, so a structural validation alone misses the problem.
* **Different distribution.** In a triangle with weights 1, 8 and 8, the light edge should appear in **20%** of trees, at either scale. In 2,500 seeded stock samples per scale, it appeared in **19.84%** at the original scale and **40.44%** at the large scale, without any failed calls. If the first edge is shuffled uniformly, always accepted, and the remaining branch uses the correct probability, the implied probability is **11/27 ≈ 40.74%**. On the same scaled fixture, exact contraction, the log-determinant comparison, and integer-weight Wilson sampling gave **19.40%**, **20.48%**, and **19.60%**, respectively. These are finite-run frequencies, not proofs of the general law.
* **Ordinary-looking weights can also fail.** A 192-vertex ring with all weights 1 samples normally. With all weights 0.01 it has the identical uniform tree law, but stock throws `ZeroDivisionError` on the tested seed.
* **Real topology, artificial stress.** On [Zachary's karate club graph](https://networkx.org/documentation/stable/reference/generated/networkx.generators.social.karate_club_graph.html), scaling the published weights by 2^40 changed all **20 of 20** paired seeded stock samples. The exact and Wilson comparators (after removing the common integer factor) and the log-determinant comparator changed **0 of 20**. This is a unit-rescaling diagnostic on real topology, not an estimate of how often working users encounter overflow or an estimate of the exact law on that graph.

## What to use

For positive integer weights and multiplicative sampling, [Wilson's loop-erased random walk](https://doi.org/10.1145/237814.237880) avoids the global determinant ratio. The included implementation selects neighbors with exact integer probabilities. If the algorithm needs contraction decisions, [the prototype](sample.py) computes weighted grounded determinants with exact integer elimination and draws an integer in `[0,total)`, accepting below `included`. This reuses the exact-count principle, not the earlier large-graph cycle accelerator. Log determinants are a useful floating-point comparator; they are not an exact replacement when rounding or ill-conditioning matters. No additive-mode, directed graph, timing, upstream adoption, or first-report claim.

[Scale.lean](Scale.lean) checks the general common-scale identity for finite families of equal-size edge sets, the count of accepting integer draws, and both triangle calculations. It does not verify IEEE arithmetic, the Python implementation, or Wilson's theorem. [Independent enumeration](check.py) matched exact weighted contraction counts on **183,060** prefixes of two tiny graphs, across all edge orders and both scales. The [API replay](replay.py) also includes K4 and the ordinary-scale controls.

## Reproduce

Tested using Python 3.12, NetworkX 3.7, NumPy 2.3.5, SciPy 1.17.0. No third-party datasets are bundled; the karate example ships in NetworkX. Run:

```sh
python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python replay.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python check.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python holdout.py
```

Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`: with cached or compiled dependencies, run `MATHLIB_DIR=/path/to/mathlib4 LEAN=/path/to/lean bash verify.sh`. [Axioms](lean.log), [replay log](stress.log), [enumeration log](exhaustive.log), [paired seed check](holdout.log), [source bundle](reproduction.zip).
