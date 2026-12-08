import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open scoped BigOperators
open Matrix
namespace CommProbe

variable {F : Type*} [Field F]
variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I]

def displacement (A : Matrix I I F) (s : I → F) : Matrix I I F :=
  fun i j => A i j * (s j - s i)

theorem simulate (A : Matrix I I F) (s x : I → F) (i : I) :
    (displacement A s *ᵥ x) i =
      (A *ᵥ (fun j => s j * x j)) i - s i * (A *ᵥ x) i := by
  simp only [mulVec, dotProduct, displacement, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem displacement_skew (A : Matrix I I F) (s : I → F)
    (h : Aᵀ = A) : (displacement A s)ᵀ = -displacement A s := by
  ext i j
  have hij : A j i = A i j := congrFun (congrFun h i) j
  simp only [transpose_apply, neg_apply, displacement, hij]
  ring

theorem from_skew_span (K K' : Matrix I I F) (X : Matrix I B F)
    (hk : Kᵀ = -K) (hk' : K'ᵀ = -K')
    (h : K * X = K' * X) (U U' : Matrix B I F)
    (hu : K * X * U = K) (hu' : K' * X * U' = K') : K = K' := by
  have ht : Xᵀ * K = Xᵀ * K' := by
    have he := congrArg Matrix.transpose h
    simpa [Matrix.transpose_mul, hk, hk'] using he
  have hr : Uᵀ * (Xᵀ * K) = K := by
    have he := congrArg Matrix.transpose hu
    simpa [Matrix.transpose_mul, hk] using he
  calc
    K = K * X * U := hu.symm
    _ = K := hu
    _ = Uᵀ * (Xᵀ * K) := hr.symm
    _ = Uᵀ * (Xᵀ * K') := by rw [ht]
    _ = Uᵀ * (Xᵀ * (K' * X * U')) := by rw [hu']
    _ = (Uᵀ * (Xᵀ * K)) * X * U' := by
      rw [ht]
      simp [Matrix.mul_assoc]
    _ = K' := by rw [hr, h, hu']

theorem diagonal_from_row_sums (A A' : Matrix I I F) (s : I → F)
    (hs : Function.Injective s) (h : displacement A s = displacement A' s)
    (z : I → F) (hz : ∀ i, z i ≠ 0) (hrow : A *ᵥ z = A' *ᵥ z) : A = A' := by
  have hoff : ∀ i j : I, i ≠ j → A i j = A' i j := by
    intro i j hj
    have he : A i j * (s j - s i) = A' i j * (s j - s i) :=
      congrFun (congrFun h i) j
    exact mul_right_cancel₀ (sub_ne_zero.mpr (fun hj' => hj (hs hj').symm)) he
  ext i j
  by_cases hij : i = j
  · subst j
    have hr : ∑ k, A i k * z k = ∑ k, A' i k * z k := by
      simpa [mulVec, dotProduct] using congrFun hrow i
    have er : ∑ k ∈ (Finset.univ.erase i), A i k * z k =
        ∑ k ∈ (Finset.univ.erase i), A' i k * z k := by
      exact Finset.sum_congr rfl fun k hk => by rw [hoff i k (Finset.ne_of_mem_erase hk).symm]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), er] at hr
    exact mul_right_cancel₀ (hz i) (add_left_cancel hr)
  · exact hoff i j hij

theorem transcript_identifies (A A' : Matrix I I F) (s : I → F)
    (hs : Function.Injective s) (hA : Aᵀ = A) (hA' : A'ᵀ = A')
    (X : Matrix I B F) (X' : Matrix I B F)
    (hX' : ∀ i b, X' i b = s i * X i b)
    (hreply : A * X = A' * X) (hreply' : A * X' = A' * X')
    (U U' : Matrix B I F)
    (hu : displacement A s * X * U = displacement A s)
    (hu' : displacement A' s * X * U' = displacement A' s)
    (z : I → F) (hz : ∀ i, z i ≠ 0) (hrow : A *ᵥ z = A' *ᵥ z) : A = A' := by
  have he (T : Matrix I I F) :
      ∀ i b, (displacement T s * X) i b = (T * X') i b - s i * (T * X) i b := by
    intro i b
    simpa only [Matrix.mul_apply, mulVec, dotProduct, hX'] using
      simulate T s (fun j => X j b) i
  apply diagonal_from_row_sums A A' s hs _ z hz hrow
  apply from_skew_span _ _ X (displacement_skew A s hA) (displacement_skew A' s hA')
  · ext i b
    simp only [he, hreply, hreply']
  · exact hu
  · exact hu'

#print axioms transcript_identifies
end CommProbe
