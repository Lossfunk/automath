# Prior-art check

Checked November 29–30, 2026. These sources support a scoped priority claim, not proof that no earlier result exists.

- [Gasieniec, Smith and Wild, FUN 2024](https://arxiv.org/abs/2403.00465): general-graph 4/3 inapproximability via chromatic index; the full version's Section 7 develops the fractional relaxation. The present lower bound is already 3/2 on bipartite instances, even though their fractional and four-slot quota schedules both meet the target.
- [Biktairov et al., SOSA 2025 full version](https://www.wild-inter.net/publications/biktairov-gasieniec-jiamjitrak-namrata-smith-wild-2025.pdf), Theorem 1.3 and Section 5: bipartite 13/12 via a 3SAT reduction with largest period 12, a clock, and phase gadgets. Conjecture 5.2 asks for a bipartite lower bound of 4/3. We credit the existing saturation/phase idea. The exact-count reduction in the preprint uses periods 2 and 4. Its new three-edge phase lock keeps the NO case infeasible even under a one-day relaxation of all long edges.
- [Wild's dissertation, Chapter 6](https://livrepository.liverpool.ac.uk/3194461/1/201381305_Aug2025.pdf) presents the related 13/12 result in the same model.
- [Agarwal, 2026](https://arxiv.org/abs/2609.10641): a 4-approximation for general graphs, an upper bound rather than a stronger hardness threshold.
- [Perfect periodic scheduling for three basic cycles](https://link.springer.com/article/10.1007/s10951-013-0331-3): exact recurrence in single-resource broadcast scheduling is a related, different model. Our obstruction uses two conflicting endpoints and rules out even nonperiodic schedules below the gap.
- [Aggarwal, Motwani, Shah and Zhu, FOCS 2003](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/2/1652/files/2025/05/Switch-Scheduling-via-Randomized-Edge-Coloring.pdf) establishes the matching model for crossbars and studies stability in a stochastic/batch setting. Related [fixed packet-deadline scheduling](https://www.cs.cityu.edu.hk/~weliang/papers/SLLL08.pdf) uses one-time jobs rather than hard sliding-window recurring service contracts.
- [Schaefer, STOC 1978, Theorem 2.1](https://doi.org/10.1145/800133.804350) yields NP-completeness of the exact-two-of-four positive Boolean relation. We do not claim a new SAT hardness result.

Searches included the exact problem name with 3/2, 1.5, 4/3, Conjecture 5.2, bipartite inapproximability, dyadic or harmonic deadlines, weights 1 and 2, and related periodic matching, timetabling, broadcast, and switch terminology. No matching 3/2 proof was found in the sources checked.
