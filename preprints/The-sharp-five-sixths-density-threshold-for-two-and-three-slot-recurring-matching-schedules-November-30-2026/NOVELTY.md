# Prior-work check, November 30, 2026

We found no matching proof of the sharp threshold with deadline set exactly `{2,3}`, nor of the equality-class feasibility criterion, in the sources checked. This is a search result, not a universal priority claim.

- [Gasieniec, Smith, and Wild, FUN 2024](https://doi.org/10.4230/LIPIcs.FUN.2024.15) introduce fractional poly density (Theorem 1.7), discuss persistence of the one-resource obstruction with deadlines (2,3,M), and ask about a density threshold. Their Figure 15 and Smith’s Figure 5.3 already give the infeasible (2,3,3) triangle, the s=1 member of our family, as the head of a tadpole. A triangle with an attached tail keeps that obstruction and does not yield the approaching-5/6 family here.
- [Biktairov et al., SOSA 2025, full version](https://www.wild-inter.net/publications/biktairov-gasieniec-jiamjitrak-namrata-smith-wild-2025.pdf), §4/§6 and Question 6.1, give general bounds and pose the 5/6 question. Their odd-cycle examples and bipartite approximation hardness do not give the threshold for the two-deadline alphabet.
- [Benjamin Mark Smith, 2025 dissertation](https://livrepository.liverpool.ac.uk/3194461/1/201381305_Aug2025.pdf), chapters 5–6 and §8.1.3, develops fractional poly density and the general sufficient threshold of 1/4, and states the exact threshold as an open problem. Its odd-cycle references and inherited (2,3,M) obstruction do not give the fixed-alphabet statement or classification.
- [Akitoshi Kawamura, STOC 2024 and longer treatment](https://arxiv.org/abs/2606.27104) proves the single-resource pinwheel threshold. It does not enforce two-vertex matching conflicts.
- [Agarwal, 2026](https://arxiv.org/abs/2609.10641) studies a 4-approximation for the optimization problem, not the exact fractional-density threshold for `{2,3}`.
- The web search also used variants of “poly density”, “polyamorous scheduling”, “recurrent matching”, “period three”, “two and three”, and “odd cycle”. Exact-period modular scheduling, assigning one progression per edge, would not encompass our short-edge schedule using two residues in a three-slot period.

The rotating-matching calculation is elementary; the content is the exact synchronization-driven feasibility theorem and sharp families with both deadlines fixed.
