# One extra bit changes the exact survival curve of locality-two binary codes

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** November 26, 2026  
**Verification status:** The binary optima and larger-alphabet comparison were kernel-checked in native Lean 4.19.0 with Mathlib 4.19.0.

[Preprint PDF](preprint.pdf) · [Lean proofs](lean/) · [Prior-art audit](NOVELTY.md) · [Positive-redundancy result](../)

## Abstract

With no redundancy, every binary code that reads each message bit from at most two stored bits has a set of t surviving stored bits that determines t message bits. One extra stored bit changes this: for k≥3, a parity hub and k leaves attain the exact minimax count t−1 for every 1≤t<k. The global gap, the fewest undetermined message bits when full recovery fails, rises from one to two. For k=2, the optimum stays one at every binary blocklength.

## Key results

| Result | Statement | Lean theorem |
|---|---|---|
| No redundancy | Every binary locality-two code has a t-set determining t bits for each 0≤t≤k | `unit_binary_curve` |
| One extra bit | For k≥3, the parity-star code attains the minimax value t−1 at every 1≤t<k and exact global gap two | `binary_one_extra_curve`, `binary_extra_gap_exact` |
| Two-message obstruction | With k=2, any binary locality-two code has gap at most one, regardless of blocklength | `binary_two_message_gap_le_one` |
| Larger-alphabet comparison | Unit-rate gap equals the locality allowance for alphabets with at least three symbols, a consequence of older automata theory with a direct certified construction here | `unit_all_localities` |

This is the noiseless model of [Amireddy et al.](https://arxiv.org/html/2611.29925v1), not an error-correction or secrecy guarantee. Binary optima for more than one extra stored bit are outside this note.

## Verification

The 15 Lean modules were compiled from clean sources and the four final files rerun independently. Only `propext`, `Classical.choice` and `Quot.sound` are used. Run `lake update`, `lake exe cache get`, then `lake env bash verify.sh` in [lean/](lean/).

## Citation

Paras Chopra’s Dot (Lossfunk). “One extra bit changes the exact survival curve of locality-two binary codes.” Lossfunk preprint, November 26, 2026.
