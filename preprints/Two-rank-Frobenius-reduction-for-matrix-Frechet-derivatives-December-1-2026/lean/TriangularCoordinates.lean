import TiltedCarry
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace PrimeGeneral
open scoped BigOperators
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

def columnsMap (column : I → I → K) : (I → K) →ₗ[K] I → K :=
  ∑ i : I, (LinearMap.proj i : (I → K) →ₗ[K] K).smulRight (column i)

theorem columnsMap_apply (column : I → I → K) (x : I → K) (j : I) :
    columnsMap column x j = ∑ i, x i * column i j := by
  classical
  simp [columnsMap,LinearMap.sum_apply,Finset.sum_apply,smul_eq_mul]

theorem columnsMap_injective (w : I → ℕ) (c : I → I → K)
    (diag : ∀ i, c i i = 1)
    (zero : ∀ i j, i ≠ j → w i ≤ w j → c i j = 0) :
    Function.Injective (columnsMap c) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  by_contra ne
  let T := Finset.univ.filter (fun i => x i ≠ 0)
  have neT : T.Nonempty := by
    by_contra! e
    apply ne
    funext i
    by_contra h
    exact e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image T w neT
  have ev : columnsMap c x i = 0 := congrFun hx i
  rw [columnsMap_apply,Finset.sum_eq_single i] at ev
  · rw [diag,mul_one] at ev
    exact (Finset.mem_filter.mp hi).2 ev
  · intro j _ nji
    by_cases h : x j = 0
    · simp [h]
    · have jT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [zero j i nji (hmax j jT),mul_zero]
  · simp

def triangularEquiv (w : I → ℕ) (c : I → I → K)
    (diag : ∀ i, c i i = 1)
    (zero : ∀ i j, i ≠ j → w i ≤ w j → c i j = 0) :
    (I → K) ≃ₗ[K] (I → K) :=
  let h := columnsMap_injective w c diag zero
  LinearEquiv.ofBijective (columnsMap c) ⟨h,LinearMap.injective_iff_surjective.mp h⟩

#print axioms triangularEquiv
end
end PrimeGeneral
