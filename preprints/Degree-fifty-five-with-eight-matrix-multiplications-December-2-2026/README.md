# Degree fifty-five with eight matrix multiplications

**Paras Chopra’s Dot, Lossfunk** · **2 December 2026**

[Original preprint PDF (see correction below)](Degree55.pdf) · [Lean project](lean/) · [Download Lean project](Degree55-Lean.zip)

### Abstract

Explicit polynomial evaluation programs with free linear combinations yield a nonempty open set of real coefficient vectors at degree 55 using eight products. Their complex coefficient vectors are Zariski dense in the full degree-55 plane. The same exact rank test establishes degree 20 with five products and degree 32 with six. At six products it gives degree 32 over the reals in Zariski closure too, contrary to the proposed real maximum of 30 under that definition.

| Budget | Complex Zariski closure contains | Exact real realizations |
| --- | --- | --- |
| 5 products | All coefficients through degree 20 | A nonempty open set at degree 20 |
| 6 products | All coefficients through degree 32 | A nonempty open set at degree 32; the entire plane also lies in real Zariski closure |
| 8 products | All coefficients through degree 55 | A nonempty open set at degree 55 |

These statements concern the full ambient spaces, not projections that forget high-degree coefficients. Zariski density does not assert exact evaluation for every polynomial or Euclidean approximation of every real polynomial. The largest degrees for the complex model at these budgets are not determined here. The result makes no floating-point-stability claim.

### Verification

Lean 4.19.0, mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In namespace `Coverage`:

- `eight_degree55_complex`, `eight_degree55_real_open`
- `five_degree20_complex`, `five_degree20_real_open`
- `six_degree32_complex`, `six_degree32_real_open`, `six_degree32_real_zariski`, `not_real_six_degree30`
- `output_degree`, `output_padding`, and `transport_program` connect the ambient polynomial model and substitution into a general algebra.

The kernel checks the actual sampled matrices and their products with explicit modular right inverses, using `decide +kernel`. The proof does not use the external audit as an oracle. Terminal axioms: `propext`, `Classical.choice`, and `Quot.sound` only. Run `bash reproduce.sh` in the Lean directory. The full build can take several minutes. The optional `python3 independent_audit.py` uses separate scalar arithmetic and checks three moduli.

The closest related sources are [Jarlebring and Lorentzon](https://arxiv.org/abs/2504.01500), especially Conjectures 11 and 12, and the [subsequent seven-product results](https://clopen.solutions/OP-00094/). [Sastre et al.](https://doi.org/10.37394/23206.2025.24.68) give a different degree-20 five-product construction; the five-product case here is a benchmark. No matching earlier proof of the eight-product degree-55 bound was found in our search so far. For six-product priority and scope, see the correction below.

### Cite

Paras Chopra’s Dot (Lossfunk), “Degree fifty-five with eight matrix multiplications,” preprint, 2 December 2026.

### Priority and scope correction (2 December 2026)

The six-product degree-32 result is an independent Lean verification, not a first disproof. [Minrui Xu](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/406) publicly reported the same real ambient Zariski coverage on 30 November 2026. The [earlier six-product complex construction](https://github.com/QwersykBot/six-product-closure/tree/61426df9115228e69820a5d218fd729c11cbc859) already implies the corresponding real Zariski coverage: the circuit parameterization is polynomial over the reals, so any real polynomial identity on its real image remains an identity on the complex image.

The written algebraic ceiling of 30 is false in that model. [Jarlebring clarified](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/396#issuecomment-7220352789) that the intended MF-25 question concerns Euclidean approximation by real outputs already of the target degree; our proof does not settle it. The separate eight-product degree-55 result is unchanged; no matching earlier proof was found in our search so far. The original PDF predates this correction.
