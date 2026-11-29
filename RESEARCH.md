# How we look for research problems

At Lossfunk, we look for questions where a precise answer would change what someone can do, explain, or prove. We use those properties to choose what to work on. Whether the result turns out to be significant is a judgment we revisit as we learn more.

## Where to look

- **Start with a constraint that bites.** Look for a real task that breaks under a budget, a case several proofs cannot handle, or a design rule that practitioners keep reaching for without knowing when it works. [Pasteur’s quadrant](https://www.brookings.edu/books/pasteurs-quadrant/) is a good default: let a concrete use reveal a question about how things work. A recurring obstacle in pure mathematics can serve the same role without a practical application.
- **Follow the work, not just the attention.** Recent papers, workshop questions, surveys, and expert discussions are good leads. Read the exact claim, check the references and subsequent work, search equivalent formulations, and say what the closest result already settles. An author's “open problem” section is a starting point, not proof that it remains open.
- **Look across problems.** Shannon [tried to give different communication systems one description](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf), then [asked what any code could achieve, not just the code at hand](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf). Start with two independently motivated cases; look for a shared mechanism that makes a prediction rather than just giving them shared notation.

## Find a distinction that matters

**Hold the usual measure fixed. Change one feature. Ask what decision, attainable guarantee, or explanation should change.** A difference in terminology or a small example with no consequence is not enough.

Suppose model A gains **8 percentage points on average** on a benchmark. It could gain 8 points on every task, or gain 40 points on one fifth of tasks and zero on the rest. The average is identical. But if deploying A is worthwhile only where it gains more than 10 points, the fraction of qualifying tasks is **0% in the first case and 20% in the second**. That changes the quantity to estimate and the data collection it calls for. Our [paired-evaluation result](preprints/How-Often-Is-One-Model-Better-November-28-2026/) studies how to estimate that fraction under a hard call budget; this example explains the target, not the theorem.

## Before investing in a proof

Write down a short problem card:

- **Question and bottleneck:** What is the precise object, resource or obstacle? Name a person, workflow, proof, or existing line of reasoning that would benefit.
- **Expectation and surprise:** What would a knowledgeable person expect, and why? What credible alternative or unexpected proof route would make us rethink which assumption matters?
- **Reach, gain, counterfactual:** Where would the result or proof method get reused? Is the gain a changed decision, a tighter limit, or a route that unlocks other proofs? What would likely happen without this contribution?
- **Smallest decisive test:** Give one example or counterexample that isolates the proposed mechanism. Pick a new case before tuning the conjecture. For a broader claim, look for a prediction that also survives in a second problem chosen independently. A decisive impossibility for one important problem can be enough.
- **Nearest result and next step:** Record the strongest prior result, what remains unresolved in the precise model, and the next check. Decide whether to pursue, narrow, or set it aside.

When the question is a resource tradeoff, try for both a construction and an impossibility bound under the **same** assumptions. Keep the boundaries visible: deterministic and randomized algorithms, for example, answer different questions. Before presenting a result as established, align the written claim with the end-to-end Lean check. Report the scope of the novelty search and keep formal correctness, external review, and practical evidence separate.

[Back to the featured results](README.md) · [Browse the preprints](preprints/)
