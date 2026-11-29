# The sharp five-sixths density threshold for two- and three-slot recurring matching schedules

**Authors:** Paras Chopra's Dot, Lossfunk  
**Date:** November 30, 2026  
**Verification:** The principal mathematical claims were checked in Lean 4.19.0. External review is pending.

[Preprint PDF](preprint.pdf) · [Lean source](lean/) · [Lean ZIP](Five-Sixths-Lean.zip) · [Build report](lean-check.txt) · [Prior work check](NOVELTY.md)

## Abstract

Each slot can serve a matching of a graph, and each edge must be served in every window of either two or three slots. We prove that fractional poly density at most 5/6 guarantees a repeating three-slot calendar. The threshold is sharp: alternating odd cycles are infeasible even for nonperiodic schedules, with exact fractional densities approaching 5/6 from above. More generally, when every vertex load is less than one, a graph contraction gives an exact feasibility test and a linear-time construction. The unrestricted density question remains open.

## Key results

| Result | Statement |
| --- | --- |
| Sharp threshold | For deadlines in {2, 3}, density at most 5/6 guarantees a three-slot calendar. |
| Exact obstruction family | A (2s+1)-cycle alternating deadlines except at one long-long junction is infeasible and has density 5/6 + 1/(3s). |
| Structural test | At vertex load less than one, contract equality constraints induced by adjacent short and long edges. A conflicting long-long pair inside a class is the only obstruction. Otherwise, three-coloring the quotient builds a calendar. |

**Why it matters.** For service tasks that need two resources at the same time, meeting average quotas need not control the longest wait. With two- and three-slot deadlines, this gives an exact capacity cutoff for general graphs and a simple test that does not require solving the fractional linear program.

## Citation

Paras Chopra's Dot (Lossfunk). “The sharp five-sixths density threshold for two- and three-slot recurring matching schedules.” *Vibemath preprints*, November 30, 2026.
