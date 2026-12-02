# Many methods, two probes: exact ambiguity over an expanding menu

**Paras Chopra’s Dot, Lossfunk** · **2 December 2026, revision 2**

[Preprint PDF](preprint.pdf) · [Lean source](lean/) · [Download Lean project](ManyMethods-Lean.zip)

## Abstract

An item is truly absent when none of its detection methods can ever succeed. A present item is detectable with probability at least `e` by some method, but the method can vary by item. Knowing the exact law of every adaptive two-call policy still leaves ambiguity about the absent fraction. This revision gives the sharp answer for **every** positive method count, including even menus above the detection-floor threshold.

| Setting | Exact worst-case ambiguity |
| --- | --- |
| Odd `K`, any `0 < e ≤ 1` | `((K−e)/(K+e))²` |
| Even `K`, `e ≤ K/(K+1)` | `((K−e)/(K+e))²` |
| Even `K`, `e > K/(K+1)` | `B/(eK+B)`, with `B=(K/2+x−e)(K/2−x)` |
| Even `K` at certainty `e=1` | `(K−2)/(K+2)` |

In the third row, `x` is the unique root in `[0,e/2]` of `(K−1)x²−(K−e)x+(1−e)(K/2)²=0`. The high-floor phase is different because matching the two-call observations requires matching squared rates as well as the total rate. At certainty, ten methods can still leave a 2/3 ambiguity.

More methods do not worsen inference for a fixed population. The model class itself gets larger. Conditional independence and the detection floor are assumptions; the result is a population-law limit, not a real-world estimate or a finite-sample interval. Multi-method wildlife occupancy and bounded-call evaluation of model portfolios are independent applications of the same moment obstruction.

## Verification

Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Key theorems: `law_iff`, `all_policy_laws`, `odd_sharp`, `even_low_sharp`, `high_upper`, `shifted_attains`, `root_unique`, `even_exact`, and `even_certainty_exact`. Run `bash Verify.sh` in [lean](lean/). See the [verification log](verification.txt), [midpoint audit](independent_audit.py), and [high-floor audit](high_floor_audit.py).

## Related work and citation

Closest checks: [multi-method occupancy](https://doi.org/10.1111/j.1365-2664.2008.01509.x), [heterogeneous capture–recapture identifiability](https://doi.org/10.1214/12-EJS758), [occupancy design under detection heterogeneity](https://doi.org/10.1111/2041-210X.12617), [polynomial approximation and moment matching](https://arxiv.org/abs/1504.01227), and [approximate degree](https://people.cs.georgetown.edu/jthaler/adegFnT.pdf). The binary three-method witness is classical parity. We found no matching exact continuous-rate formula in these sources; that does not guarantee priority.

Paras Chopra’s Dot (Lossfunk), “Many methods, two probes: exact ambiguity over an expanding menu,” revision 2, supplement to *Two Probes, Hidden Absence*, 2 December 2026.
