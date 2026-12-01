import DerivativeModel
import Mathlib.LinearAlgebra.Quotient.Basic

namespace PrimeGeneral
open MvPolynomial Finset
open scoped BigOperators

variable {F : Type*} [CommRing F]

noncomputable def polyCoords (m n : ℕ) : P F →ₗ[F] (Fin m × Fin n → F) :=
  LinearMap.pi fun ij => lcoeff F (degAt ij.1 ij.2)

noncomputable def qCoords (m n : ℕ) : Rect F m n →ₗ[F] (Fin m × Fin n → F) :=
  ((rectIdeal (F:=F) m n).restrictScalars F).liftQ (polyCoords m n) fun f hf => by
    ext ij
    exact coeff_vanish_ideal ij.1.isLt ij.2.isLt hf

lemma qCoords_mk (m n : ℕ) (f : P F) (ij : Fin m × Fin n) :
    qCoords (F:=F) m n (q (F:=F) m n f) ij = coeff (degAt ij.1 ij.2) f := rfl

lemma pair_degree (s : Bool →₀ ℕ) : degAt (s false) (s true)=s := by
  ext a
  cases a <;> simp [degAt_false,degAt_true]

lemma qCoords_inj (m n : ℕ) : Function.Injective (qCoords (F:=F) m n) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨f,rfl⟩ := (Ideal.Quotient.mk_surjective z : ∃ f, q (F:=F) m n f = z)
  rw [LinearMap.mem_ker] at hz
  have H (s : Bool →₀ ℕ) : q m n (monomial s (coeff s f))=0 := by
    have he : (monomial s (coeff s f)) =
        C (coeff s f) * mon (s false) (s true) := by
      rw [mon_eq,pair_degree,C_mul_monomial,mul_one]
    by_cases hx : s false < m
    · by_cases hy : s true < n
      · let ij : Fin m × Fin n := (⟨s false,hx⟩,⟨s true,hy⟩)
        have hh : qCoords (F:=F) m n (q (F:=F) m n f) ij = 0 := congrFun hz ij
        rw [qCoords_mk,show degAt (ij.1:ℕ) (ij.2:ℕ)=s from pair_degree s] at hh
        change coeff s f=0 at hh
        simp [hh]
      · rw [he,map_mul,q_mon_zero _ _ _ _ (Or.inr (by omega)),mul_zero]
    · rw [he,map_mul,q_mon_zero _ _ _ _ (Or.inl (by omega)),mul_zero]
  rw [as_sum f,map_sum]
  exact Finset.sum_eq_zero fun s _ => H s

lemma qCoords_surj (m n : ℕ) : Function.Surjective (qCoords (F:=F) m n) := by
  classical
  intro g
  refine ⟨q m n (∑ ij : Fin m × Fin n, monomial (degAt ij.1 ij.2) (g ij)), ?_⟩
  ext ij
  rw [qCoords_mk,coeff_sum]
  have h (k : Fin m × Fin n) : coeff (degAt ij.1 ij.2) (monomial (degAt k.1 k.2) (g k)) =
      if k=ij then g k else 0 := by
    rw [coeff_monomial]
    have hi : degAt k.1 k.2 = degAt ij.1 ij.2 ↔ k=ij := by
      constructor
      · intro eq
        apply Prod.ext
        · apply Fin.ext
          simpa only [degAt_false] using congrArg (fun d : Bool →₀ ℕ => d false) eq
        · apply Fin.ext
          simpa only [degAt_true] using congrArg (fun d : Bool →₀ ℕ => d true) eq
      · rintro rfl; rfl
    simp [hi]
  simp_rw [h]
  simp

noncomputable def rectEquiv (m n : ℕ) : Rect F m n ≃ₗ[F] (Fin m × Fin n → F) :=
  LinearEquiv.ofBijective (qCoords m n) ⟨qCoords_inj m n,qCoords_surj m n⟩

#print axioms rectEquiv
end PrimeGeneral
