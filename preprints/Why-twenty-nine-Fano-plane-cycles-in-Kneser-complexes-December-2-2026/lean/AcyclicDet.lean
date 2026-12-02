import ToggleMatching
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.OrderOfElement

open scoped BigOperators
namespace KneserIntegral

variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]

/-- If every off-diagonal support edge belongs to a directed relation with no
cycle, only the identity permutation contributes to the determinant. -/
theorem det_of_acyclic_support (M : Matrix J J R)
    (h : ∀ (k : ℕ), 0<k → ∀ a : ℕ→J, a k=a 0 →
      (∀ j<k, a (j+1)≠a j ∧ M (a (j+1)) (a j) ≠ 0) → False) :
    M.det = ∏ i, M i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm J)]
  · simp
  · intro σ _ hσ
    by_cases hp : ∃ i, M (σ i) i=0
    · obtain ⟨i,hi⟩ := hp
      rw [Finset.prod_eq_zero (f := fun j => M (σ j) j) (Finset.mem_univ i) hi,smul_zero]
    · have hn : ∀ i, M (σ i) i ≠ 0 := fun i hi => hp ⟨i,hi⟩
      have hi : ∃ i, σ i ≠ i := by
        classical
        by_cases hh : ∃ i, σ i ≠ i
        · exact hh
        · push_neg at hh
          exfalso
          apply hσ
          ext i
          exact hh i
      obtain ⟨i,hi⟩ := hi
      let a (k : ℕ) : J := (σ^k) i
      have hstep (j : ℕ) : a (j+1) = σ (a j) := by
        simp [a,pow_succ',Equiv.Perm.mul_apply]
      have h0 : a 0=i := by simp [a]
      have hne (j : ℕ) : σ (a j) ≠ a j := by
        induction j with
        | zero => rwa [h0]
        | succ j ih =>
          rw [hstep]
          exact fun he => ih (σ.injective he)
      have hc : a (orderOf σ) = a 0 := by simp [a,pow_orderOf_eq_one]
      exact False.elim (h (orderOf σ) (orderOf_pos σ) a hc
        (fun j _ => by rw [hstep]; exact ⟨hne j,hn _⟩))
  · simp

noncomputable def matrixEquiv (M : Matrix J J R) (h : IsUnit M.det) :
    (J → R) ≃ₗ[R] (J → R) :=
  LinearEquiv.ofLinear M.mulVecLin M⁻¹.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, M.mul_nonsing_inv h, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, M.nonsing_inv_mul h, Matrix.mulVecLin_one])

theorem matrixEquiv_apply (M : Matrix J J R) (h : IsUnit M.det) (x : J → R) :
    matrixEquiv M h x = M.mulVecLin x := rfl

namespace Toggle
variable {I : Type*} [DecidableEq I]

theorem matched_lower_unique (F : Finset I → Prop) (pivot : ℕ → I)
    {s t : ℕ} {a a' b : Finset I} (h : matched F pivot s a b)
    (h' : matched F pivot t a' b) : a=a' := by
  have he := removed_unique F pivot b h.2.2 h'.2.2
  rw [he] at h
  exact h.1.trans h'.1.symm

/-- The signed boundary block of a staged toggle matching is invertible
over any commutative ring whenever matched facets have unit coefficients. -/
theorem matched_det (F : Finset I → Prop) (pivot : ℕ → I)
    (L U : J → Finset I) (τ : J → ℕ) (hL : Function.Injective L)
    (hpair : ∀ i, matched F pivot (τ i) (L i) (U i))
    (M : Matrix J J R)
    (hsupp : ∀ i j, M i j ≠ 0 → ∃ v ∈ U j, L i = (U j).erase v) :
    M.det = ∏ i, M i i := by
  apply det_of_acyclic_support M
  intro k hk a hc steps
  apply matching_acyclic F pivot k hk (L ∘ a) (U ∘ a) (τ ∘ a) (congrArg L hc)
  · intro j _; exact hpair _
  · intro j hj; exact hsupp _ _ (steps j hj).2
  · intro j hj s hm
    exact (steps j hj).1 (hL (matched_lower_unique F pivot hm (hpair _)))

theorem matched_det_unit (F : Finset I → Prop) (pivot : ℕ → I)
    (L U : J → Finset I) (τ : J → ℕ) (hL : Function.Injective L)
    (hpair : ∀ i, matched F pivot (τ i) (L i) (U i))
    (M : Matrix J J R)
    (hsupp : ∀ i j, M i j ≠ 0 → ∃ v ∈ U j, L i = (U j).erase v)
    (hdiag : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [matched_det F pivot L U τ hL hpair M hsupp]
  classical
  choose u hu using hdiag
  exact ⟨∏ i, u i, by simp [hu]⟩

end Toggle
end KneserIntegral
#print axioms KneserIntegral.Toggle.matched_det_unit
