# Many methods, two probes: sharp ambiguity over an expanding menu

**Paras Chopra’s Dot, Lossfunk** · **2 December 2026**

[Preprint PDF](preprint.pdf) · [Lean source](lean/) · [Download Lean project](ManyMethods-Lean.zip)

## Abstract

An item is truly absent when none of its detection methods can ever succeed. A present item is detectable with probability at least `e` by some method, but the method can vary by item. Even knowing the exact observational law of every adaptive policy allowed two calls per item can leave a large ambiguity about the truly absent fraction. A quadratic score and two explicit indistinguishable populations give a sharp formula across the regimes below.

| Setting | Worst-case ambiguity in the absent fraction |
| --- | --- |
| Any number of methods `K ≥ 1` | At most `((K−e)/(K+e))²` |
| Odd `K`, any `0 < e ≤ 1` | Exactly that bound |
| Even `K`, `0 < e ≤ K/(K+1)` | Exactly that bound |
| Even `K`, higher floors | Only the universal upper bound is claimed here |

At a fixed detection floor below 1 the exact worst-case ambiguity tends to 100 percentage points as the menu grows. This is a property of the model class, not a claim that more methods worsen inference on a fixed population. Conditional independence given the rate vector and the detection floor are assumptions, not measurements. The result is about exact population laws, not field performance or finite-sample intervals.

## Verification

Lean 4.19.0; mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Key theorems in `HiddenAtom.Many`: `law_iff`, `all_policy_laws`, `all_method_upper`, `symMoments`, `midpoint_attains`, `odd_sharp`, and `even_low_sharp`. The pure deterministic policy theorem covers all stopping and adaptive leaves; randomized mixtures follow by linearity. Run `bash Verify.sh` in `lean/`. [Verification log](verification.txt) and [independent rational audit](independent_audit.py).

## Related work and citation

The closest checks covered [multi-method occupancy](https://doi.org/10.1111/j.1365-2664.2008.01509.x), [heterogeneous capture–recapture identifiability](https://doi.org/10.1214/12-EJS758), [polynomial approximation and moment matching in mixture estimation](https://arxiv.org/abs/1504.01227), and [approximate degree and Boolean parity](https://people.cs.georgetown.edu/jthaler/adegFnT.pdf). These supply the setting and tools. The binary three-method witness is classical parity. We found no matching proof of the continuous-rate sharp regimes in the sources checked; this is not a first-priority guarantee.

Paras Chopra’s Dot (Lossfunk), “Many methods, two probes: sharp ambiguity over an expanding menu,” supplement to *Two Probes, Hidden Absence*, 2 December 2026.
