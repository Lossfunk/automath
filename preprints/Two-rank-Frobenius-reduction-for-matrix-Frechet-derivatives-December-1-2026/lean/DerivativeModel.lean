import PrimeGeneral
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Polynomial.Derivative

namespace PrimeGeneral
open MvPolynomial Finset
open scoped BigOperators

variable {F : Type*} [CommRing F]

/-- The formal matrix derivative of a monomial of degree d+1 is represented
by the sum of all d+1 left/right products on the truncated monomial basis. -/
noncomputable def derivativeMonomial (m n d : ℕ) : Module.End F (Rect F m n) :=
  ∑ i ∈ range (d+1),
    (Algebra.lmul F (Rect F m n) (q m n Xp))^i *
    (Algebra.lmul F (Rect F m n) (q m n Yp))^(d-i)

theorem derivative_equals_left_mul (m n d : ℕ) :
    derivativeMonomial (F:=F) m n d = Algebra.lmul F (Rect F m n) (q m n (geom d)) := by
  simp only [derivativeMonomial,geom,map_sum,mon,map_mul,map_pow]

lemma lmul_pow_eq_zero_iff (m n k : ℕ) (f : Rect F m n) :
    (Algebra.lmul F (Rect F m n) f)^k=0 ↔ f^k=0 := by
  rw [←map_pow,←(Algebra.lmul F (Rect F m n)).map_zero]
  exact (Algebra.lmul_injective (R:=F) (A:=Rect F m n)).eq_iff

variable [IsDomain F] (p : ℕ) [Fact p.Prime] [CharP F p]

theorem monomial_scalar_derivatives_zero :
    Polynomial.derivative ((Polynomial.X : Polynomial F)^(p^2))=0 ∧
    Polynomial.derivative ((Polynomial.X : Polynomial F)^(p^2)+(Polynomial.X)^(p^2+p))=0 := by
  have hp : (p:F)=0 := CharP.cast_eq_zero F p
  have h₁ : ((p^2 : ℕ):F)=0 := by push_cast; simp [hp]
  have h₂ : ((p^2+p : ℕ):F)=0 := by push_cast; simp [hp]
  simp [Polynomial.derivative_add,Polynomial.derivative_X_pow,h₁,h₂]

theorem formal_derivative_distinct_indices :
    let L := derivativeMonomial (F:=F) (Side p) (Side p) (p^2-1)
    let M := L + derivativeMonomial (F:=F) (Side p) (Side p) (p^2+p-1)
    L^p≠0 ∧ L^(p+1)=0 ∧ M^(p+1)≠0 ∧ M^(p+2)=0 := by
  dsimp
  simp only [derivative_equals_left_mul,←map_add, lmul_pow_eq_zero_iff]
  exact prime_square_exact_indices (F:=F) p

#print axioms monomial_scalar_derivatives_zero
#print axioms formal_derivative_distinct_indices
end PrimeGeneral
