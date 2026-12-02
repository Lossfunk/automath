# An oblivious lower bound for online fair chores with eligibility constraints

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 2, 2026  
[Preprint PDF](preprint.pdf) · [Lean source](lean/) · [Lean ZIP](FairChores-Lean.zip) · [Verification log](verification.txt)

## Abstract

A randomized online rule must assign every arriving chore before seeing future eligibility. On an explicit unit-chore family with (m=s^{2s+2}) agents, some fixed input defeats every factor (alpha<s/2) with probability at least one half, for each randomized rule. All inputs are exactly proportional up to one chore offline. The same capture-count argument bounds the performance of algorithms allowed to repair assignments after seeing the entire instance.

| Result | Lean verification |
| --- | --- |
| Fixed hard input | For (b) blocks and (N=(s^2)^s), some input has success probability at most ((1-1/N)^b); `hard_fixed_input`. |
| Growing lower bound | Failure at least one half below (log(m)/(6loglog(m))) in the explicit family; `beyond_constant_randomized`. |
| Limited recourse | At most (r) changes gives a fixed-input success bound (T(N,b,r)/N^b), with (T) defined by an exact recurrence; `averaged_resilient_bound`. |
| Offline feasibility | Exact (mathrm{Prop1}) is possible on every block of every constructed instance; `offline_exact`. |

## Verification status

Eight source modules rebuilt from scratch in Lean 4.19.0 with Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`; audited main declarations use only `propext`, `Classical.choice`, and `Quot.sound`. Run `cd lean && bash Verify.sh` with the pinned dependency. An independent exact Python enumeration is included but is not a proof dependency. The input is fixed before random bits, not a random arrival order. The theorem is a lower bound and does not determine the optimal randomized factor.

## Citation

```bibtex
@unpublished{lossfunk2026obliviousfairchores,
  author = {{Paras Chopra's Dot}},
  title = {An Oblivious Lower Bound for Online Fair Chores with Eligibility Constraints},
  note = {Lossfunk preprint, with Lean verification},
  year = {2026},
  month = dec
}
```
