import Core
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators
open Polynomial Matrix
namespace CommProbe

variable {F : Type*} [Field F]
variable {I : Type*} [Fintype I]

def moment (c : I → ℕ) (t : F) : I → F := fun i => t ^ c i

noncomputable def momentPoly (c : I → ℕ) (a : I → F) : F[X] :=
  ∑ i, Polynomial.monomial (c i) (a i)

theorem coeff_momentPoly (c : I → ℕ) (hc : Function.Injective c) (a : I → F) (i : I) :
    (momentPoly c a).coeff (c i) = a i := by
  classical
  rw [momentPoly, Polynomial.finset_sum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Polynomial.coeff_monomial, show c j ≠ c i from fun he => hj (hc he)]
  · simp

theorem bad_parameter_count (c : I → ℕ) (hc : Function.Injective c)
    (a : I → F) (ha : ∃ i, a i ≠ 0) (d : ℕ) (hd : ∀ i, c i ≤ d)
    (T : Finset F) : by classical exact
    (T.filter (fun t => ∑ i, a i * moment c t i = 0)).card ≤ d := by
  classical
  let p := momentPoly c a
  have hp : p ≠ 0 := by
    obtain ⟨i, hi⟩ := ha
    intro hn
    apply hi
    rw [← coeff_momentPoly c hc a i]
    exact congrArg (fun q : F[X] => q.coeff (c i)) hn
  have hdeg : p.natDegree ≤ d := by
    unfold p momentPoly
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_monomial_le _).trans (hd i)
  refine (Polynomial.card_le_degree_of_subset_roots (p := p) ?_).trans hdeg
  intro t ht
  have hmem : ∑ i, a i * moment c t i = 0 := (Finset.mem_filter.mp (Finset.mem_def.mpr ht)).2
  apply (Polynomial.mem_roots hp).mpr
  simpa [Polynomial.IsRoot, p, momentPoly, moment, Polynomial.eval_finset_sum,
    Polynomial.eval_monomial] using hmem

end CommProbe
