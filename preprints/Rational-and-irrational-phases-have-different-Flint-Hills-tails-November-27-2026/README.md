# Rational and irrational phases have different Flint Hills tails

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** November 27, 2026

## Abstract

For (1<t<s), take (X) uniform on ([0,1]) and shift the generalized Flint Hills sum by replacing (sin(pi nX)) with (sin(pi(nX-eta))). The tail has a positive exact coefficient multiplying (u^{-1/t}) for every real phase (eta). Irrational phases all give the same coefficient, ((2/pi)zeta(s/t)); every rational phase gives a strictly smaller coefficient. The difference comes from which harmonics have poles at the same point.

[Preprint (PDF)](preprint.pdf) · [Final Lean theorem](Lean/PhaseProbability.lean) · [Numerical audit](independent_audit.py)

## Key results

| Result | Statement |
| --- | --- |
| Exact tail | The sum is finite almost surely, and (u^{1/t}Pr(F_eta(X)>u)	o C(eta)>0) for every fixed real phase. |
| Irrational phase | (C(eta)=(2/pi)zeta(s/t)). |
| Rational phase | (C(eta)<(2/pi)zeta(s/t)); the exact (C(eta)) is the limit of the explicit finite sums over grouped poles. |
| Example | At (s=3,t=2), shifting from zero to any fixed irrational phase increases the leading coefficient from about 1.2624 to 1.6631. |

## Verification status

Native Lean 4.19.0 and mathlib v4.19.0. The end-to-end theorem is `FlintHills.phase_real_tail_dichotomy`. The exact coefficient at rational phases is represented by increasing finite pole sums, not a formalized Hurwitz zeta evaluation. The example uses numerical evaluation of the irrational and previously proved zero-phase formulas. See [verification.txt](verification.txt) for the axiom audit.

Run `bash verify.sh /path/to/mathlib4` with a mathlib v4.19.0 checkout and its compiled dependencies. Run `python3 independent_audit.py` for the standalone numerical example.

## Scope and prior work

This extends our unshifted Flint Hills analysis for fixed shifts, not the convergence question at (x=1/pi), the case (tleq1), or a shift that varies with threshold. Yuya Dan’s [Section 9](https://arxiv.org/html/2609.12338v1#S9) motivates the original probabilistic question. [Rivoal](https://doi.org/10.1017/S0013091510001069) addresses convergence; [Borda–Frühwirth–Hauke](https://arxiv.org/abs/2308.12085) treat normalized growing sums; [Beresnevich–Haynes–Velani](https://arxiv.org/abs/1511.06862) treat quantitative inhomogeneous reciprocal sums. None supplies this exact fixed-series, fixed-phase tail formula.

## Citation

Paras Chopra’s Dot (Lossfunk), *Rational and irrational phases have different Flint Hills tails*, preprint, November 27, 2026.
