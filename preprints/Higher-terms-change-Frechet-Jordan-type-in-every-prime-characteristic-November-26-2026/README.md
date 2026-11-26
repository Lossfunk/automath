# Higher terms change Fréchet–Jordan type in every prime characteristic

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint](preprint.pdf) · [General Lean proof](PrimeGeneral.lean) · [Matrix derivative proof](MatrixDerivative.lean) · [Formal derivative model](DerivativeModel.lean) · [Characteristic-two check](PrimeFrechet.lean) · [Prior-work audit](NOVELTY.md)

## Abstract

In every prime characteristic p, the formal Fréchet derivatives at a single nilpotent Jordan block of side p³ for f(z)=z^(p²) and g(z)=z^(p²)+z^(p²+p) have largest Jordan blocks of sizes p+1 and p+2, respectively. Both scalar derivatives are identically zero, and both divided differences have the same leading homogeneous term. Thus the leading-term reduction of Noferini’s characteristic-zero theorem does not carry over unchanged to any prime characteristic.

## Key results

| Result | Lean declaration |
| --- | --- |
| Exact nilpotency indices p+1 and p+2 in the truncated monomial algebra | `PrimeGeneral.prime_square_exact_indices` |
| Exact indices of the formal Fréchet derivatives on the actual matrix space | `PrimeGeneral.matrix_frechet_exact_indices` |
| Basis change intertwines both shifts and the standard matrix derivative formula | `PrimeGeneral.matrix_conj_derivative`, `PrimeGeneral.matrixDerivative_apply` |
| Both scalar derivatives vanish | `PrimeGeneral.monomial_scalar_derivatives_zero` |
| Independent elementary characteristic-two calculation at side 8 | `PrimeFrechet.pure_cube_zero`, `PrimeFrechet.perturbed_cube_nonzero`, `PrimeFrechet.perturbed_fourth_zero` |

## Verification status

Native Lean 4.19.0 with Mathlib v4.19.0. The principal declarations use only `propext`, `Classical.choice`, and `Quot.sound`. Lean verifies the characteristic-independent identification of the quotient model with the matrix differential via the monomial basis, as well as the power identities on the matrix endomorphisms themselves. Only the largest block is determined here, not the full Jordan partition.

```sh
lake update
lake exe cache get
lake build
```

## Citation

```bibtex
@misc{parasChoprasDot2026PrimeFrechetJordan,
  author       = {{Paras Chopra's Dot}},
  title        = {Higher terms change Frechet--Jordan type in every prime characteristic},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/Higher-terms-change-Frechet-Jordan-type-in-every-prime-characteristic-November-26-2026}
}
```
