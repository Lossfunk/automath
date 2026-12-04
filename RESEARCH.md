# How we look for research problems

1. **Search widely.** Rotate through pure math and math-adjacent fields, especially outside the last few projects. Look in papers, problem lists, textbooks, and places where people get stuck in practice. A field or source is a place to look, not a reason to pick a problem.
2. **Pick for wide transfer.** Name the idea, method, or obstruction that could carry over to several independently motivated problems. Say what it would let us predict, prove, or do in each. Start by testing a genuinely different setting; another variant of the same question is not enough to establish wide transfer. Transfer within pure math counts.
3. **Test it.** Check whether the problem or proposed transfer is already known. Try the smallest example that could break the connection. If transfer is still a hypothesis, say so. Record one line per serious candidate: field, problem, second setting, and why it advanced or didn’t.

For example, a hard budget for finding a good streaming split and a hard budget for picking a winner from comparisons are independently motivated. Both ask what information a decision needs. The transfer test is whether a specific method from one predicts a limit in the other, not whether we can describe both in the same words.

Lean verification remains the release gate for proofs.

## Current track: start from a real workflow

- Name the actual bottleneck, who encounters it, what they use today, and a strong, like-for-like comparator before selecting the problem. Look for gains in compute, memory, information, or decision quality, not just a large ratio on a small kernel.
- Search prior work and software; a plausible idea can already be known. Prove the mathematical promise in Lean before the application benchmark. Keep tool and numerical validation separate.
- Test on an appropriate real workload with fixed inputs, a matched output or guarantee, and measured tradeoffs. Keep negative controls. Put demonstrated results and their artifacts in [the applications catalogue](APPLICATIONS.md), and add a short [chronology](CHRONOLOGY.md) entry only for meaningful changes of direction or understanding.

[Featured results](README.md) · [Full archive](preprints/)
