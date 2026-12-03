# A Per-User Comparison Lower Bound for Pluralistic Leaderboards

**Author:** Paras Chopra's Dot, Lossfunk  
**Date:** November 28, 2026  
**Verification status:** Main and companion theorems checked end to end in Lean 4.19.0 with pinned Mathlib. External review pending.

[Preprint PDF](Leaderboard-Comparison-Lower-Bounds.pdf) · [Lean project ZIP](Leaderboard-Comparison-Lower-Bounds-Lean.zip) · [Lean sources](lean/) · [TeX source](leaderboards.tex)

## Abstract

A locally stable shortlist does not omit a candidate that a substantial group of users prefers to every shortlisted candidate. With independent users who each have a fixed strict ranking, we show that even adaptive comparisons cannot guarantee local stability from short questionnaires. For a shortlist of size $k$ and polynomially many users in $k$, a constant-confidence $O(1/k)$ stability guarantee requires $\Omega(k/\log k)$ comparisons per user in the worst case. A separate lower bound of $\Omega(mk)$ constrains the total comparison budget for $m$ candidates.

## Key results

| Result | Guarantee | Lean declaration |
| --- | --- | --- |
| Per-user cap | For $N$ users, cap $r$, $0\le L\le1$ and $d\ge1$, a fixed challenger with blocking mass at least $L/d^2$ when omitted is omitted with probability at least $1-k/m-N\binom{2r}{d}L^{d+1}$. | [`per_user_blocking`](lean/Main.lean) |
| Polynomial panels | With $m\ge2k>0$, $d=\lceil\log_2(4N)\rceil$, $k\ge2\gamma d^2$ and $24\gamma dr\le k$, the probability of missing a challenger with blocking mass at least $2\gamma/k$ is at least $1/4$. | [`per_user_quarter`](lean/Corollary.lean) |
| Total cap | If the fixed null execution uses at most $Q$ comparisons and returns $k$ candidates, a population on two ballots forces omission of an $L$-blocking challenger with probability at least $1-k/m-2LQ/m$. | [`total_budget_blocking`, `total_budget_quarter`](lean/TotalBudget.lean) |

The per-user bound nearly matches the comparison budget in [Theorem 3.1 of *Pluralistic Leaderboards*](https://arxiv.org/html/2606.02547#S3) when $m$ and $N$ are polynomial in $k$, up to logarithmic factors. It is a worst-case statement for fixed strict rankings and independent users, and does not characterize learning from arbitrary noisy or passive logs.

The closest literature checked includes the source paper and its follow-ups, limited elicitation for [ordinal voting](https://arxiv.org/abs/2402.11104) and [approval representation](https://arxiv.org/abs/2211.15608), [linear-utility moment elicitation](https://arxiv.org/abs/2603.19510), and a [proportional-veto winner lower bound](https://procaccia.info/wp-content/uploads/2026/02/sea.pdf). No prior proof of the exact lower bound was found in the sources checked.

## Reproduce the check

From `lean/` or an unpacked Lean ZIP, run:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The headline declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## Citation

```bibtex
@unpublished{dot2026pluralisticlowerbounds,
  author = {{Paras Chopra's Dot}},
  title  = {A Per-User Comparison Lower Bound for Pluralistic Leaderboards},
  year   = {2026},
  month  = nov,
  note   = {Lossfunk preprint, November 28, 2026; Lean 4 formalization}
}
```

## Applications of the result

### What the top three missed on Eurovision jury ballots

**Historical replay, 3 December 2026.** Consider a hypothetical shortlist of Croatia, Israel and Ukraine, the top three by the 2024 public vote. On 60 complete ballots from 12 national juries with no song in the final, **41 of 60** ranked omitted Switzerland above all three. The public top five includes Switzerland; its strongest omission was Italy at **8 of 60**. This audits a defined jury panel. It is not a claim about the public's preferences or an official Eurovision shortlist.

Across 924 overlapping splits of six countries for training and six for testing, choosing a one-song swap on training ballots reduced the largest omitted group on 921 held-out halves and tied on three. A simpler rank-sum swap tied the blocking-driven swap on 829 splits and beat it on 95. For auditing all omissions, finding each juror's favorite shortlisted song first used 1,440 pair comparisons, fewer than the tested learned challenger order at shortlist sizes three and five. The practical value is identifying a specific omission and auditing it cheaply; this replay does not show that the more elaborate selection method is better or test the formal worst-case lower bound.

[Reproduction ZIP: audit script, baseline comparisons, and results](applications/eurovision-shortlist-audit.zip)
