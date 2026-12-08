import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open Finset
set_option linter.unusedSectionVars false

noncomputable section

namespace Spillover

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Cube (V : Type*) := V → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def chi (S : Finset V) (x : Cube V) : ℝ := ∏ i ∈ S, sign (x i)

def flip (v : V) (x : Cube V) : Cube V := Function.update x v (!(x v))

theorem flip_involutive (v : V) : Function.Involutive (flip v : Cube V → Cube V) := by
  intro x
  funext i
  by_cases h : i = v
  · subst i; simp [flip]
  · simp [flip, Function.update_of_ne h]

def flipEquiv (v : V) : Cube V ≃ Cube V where
  toFun := flip v
  invFun := flip v
  left_inv := flip_involutive v
  right_inv := flip_involutive v

@[simp] theorem sign_flip (x : Bool) : sign (!x) = - sign x := by cases x <;> norm_num [sign]
@[simp] theorem sign_sq (x : Bool) : (sign x)^2 = 1 := by cases x <;> norm_num [sign]

theorem chi_flip (v : V) (S : Finset V) (x : Cube V) :
    chi S (flip v x) = if v ∈ S then -chi S x else chi S x := by
  classical
  by_cases h : v ∈ S
  · simp only [h, if_true]
    have hh : chi (S.erase v) (flip v x) = chi (S.erase v) x := by
      apply prod_congr rfl
      intro i hi
      simp [flip, Function.update_of_ne (ne_of_mem_erase hi)]
    unfold chi at hh ⊢
    rw [← prod_erase_mul S _ h, ← prod_erase_mul S _ h, hh]
    simp [flip]
  · simp only [h, if_false]
    apply prod_congr rfl
    intro i hi
    have hn : i ≠ v := fun e => h (e ▸ hi)
    simp [flip, Function.update_of_ne hn]

def avg (f : Cube V → ℝ) : ℝ := (∑ x, f x) / Fintype.card (Cube V)

theorem avg_zero_of_flip (v : V) (f : Cube V → ℝ) (h : ∀ x, f (flip v x) = - f x) :
    avg f = 0 := by
  have he : (∑ x, f (flip v x)) = ∑ x, f x := (flipEquiv v).sum_comp f
  simp_rw [h] at he
  rw [sum_neg_distrib] at he
  unfold avg
  rw [show (∑ x, f x) = 0 by linarith]
  simp

theorem chi_orthogonal (S T : Finset V) :
    avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  classical
  by_cases h : S = T
  · subst T
    simp only [if_true]
    have ho : ∀ x, chi S x * chi S x = 1 := by
      intro x
      unfold chi
      rw [← prod_mul_distrib]
      apply prod_eq_one
      intro i hi
      simpa [pow_two] using sign_sq (x i)
    simp_rw [ho]
    have hn : (Fintype.card (Cube V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold avg
    simp [hn]
  · simp only [h, if_false]
    have hh : ¬ S ⊆ T ∨ ¬ T ⊆ S := by
      by_contra! hc
      exact h (Subset.antisymm hc.1 hc.2)
    rcases hh with hs|ht
    · obtain ⟨i, hiS, hiT⟩ := not_subset.mp hs
      apply avg_zero_of_flip i
      intro x
      simp [chi_flip, hiS, hiT]
    · obtain ⟨i, hiT, hiS⟩ := not_subset.mp ht
      apply avg_zero_of_flip i
      intro x
      simp [chi_flip, hiS, hiT]


def mask (x : Cube V) : Finset V := univ.filter fun i => x i = false

def unmask (S : Finset V) : Cube V := fun i => if i ∈ S then false else true

@[simp] theorem mem_mask (x : Cube V) (i : V) : i ∈ mask x ↔ x i = false := by simp [mask]

@[simp] theorem mask_unmask (S : Finset V) : mask (unmask S) = S := by
  ext i
  rw [mem_mask]
  by_cases h : i ∈ S <;> simp [unmask, h]

@[simp] theorem unmask_mask (x : Cube V) : unmask (mask x) = x := by
  funext i
  cases h : x i <;> simp [unmask, h]

def maskEquiv : Cube V ≃ Finset V where
  toFun := mask
  invFun := unmask
  left_inv := unmask_mask
  right_inv := mask_unmask

theorem chi_mask_comm (x y : Cube V) : chi (mask x) y = chi (mask y) x := by
  classical
  have he (s : Finset V) (z : Cube V) :
      chi s z = ∏ _i ∈ s.filter (fun i => z i = false), (-1:ℝ) := by
    unfold chi
    rw [prod_filter]
    apply prod_congr rfl
    intro i hi
    cases h : z i <;> simp [sign, h]
  rw [he, he]
  congr 1
  ext i
  simp only [mem_filter, mem_mask]
  exact and_comm

theorem chi_dual (x y : Cube V) :
    (∑ S : Finset V, chi S x * chi S y) =
      if x = y then (Fintype.card (Cube V) : ℝ) else 0 := by
  classical
  rw [← (maskEquiv (V := V)).sum_comp (fun S => chi S x * chi S y)]
  change (∑ z : Cube V, chi (mask z) x * chi (mask z) y) = _
  have hc : (∑ z : Cube V, chi (mask z) x * chi (mask z) y) =
      ∑ z : Cube V, chi (mask x) z * chi (mask y) z := by
    apply sum_congr rfl
    intro z hz
    rw [chi_mask_comm z x, chi_mask_comm z y]
  rw [hc]
  have hp : (0 : ℝ) < Fintype.card (Cube V) := by exact_mod_cast Fintype.card_pos
  have hq := chi_orthogonal (mask x) (mask y)
  unfold avg at hq
  rw [div_eq_iff (ne_of_gt hp)] at hq
  have hm : mask x = mask y ↔ x = y := (maskEquiv (V:=V)).injective.eq_iff
  rw [if_congr hm rfl rfl] at hq
  rw [hq]
  by_cases h : x = y <;> simp [h]

def coeff (f : Cube V → ℝ) (S : Finset V) : ℝ := avg fun x => f x * chi S x

theorem expansion (f : Cube V → ℝ) (x : Cube V) :
    (∑ S : Finset V, coeff f S * chi S x) = f x := by
  classical
  let k : ℝ := Fintype.card (Cube V)
  have hk : k ≠ 0 := by dsimp [k]; exact_mod_cast Fintype.card_ne_zero
  have he : (∑ S : Finset V, coeff f S * chi S x) =
      (∑ y : Cube V, f y * (∑ S : Finset V, chi S x * chi S y)) / k := by
    unfold coeff avg
    change (∑ S : Finset V, ((∑ y, f y * chi S y) / k) * chi S x) = _
    simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro y hy
    rw [Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro a ha
    ring
  rw [he]
  simp_rw [chi_dual, mul_ite, mul_zero]
  rw [sum_eq_single x]
  · simp [k, hk]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

theorem coeff_vanish (f : Cube V → ℝ) (star S : Finset V)
    (hf : ∀ x y, (∀ i ∈ star, x i = y i) → f x = f y) (hS : ¬ S ⊆ star) :
    coeff f S = 0 := by
  obtain ⟨i, hi, hnot⟩ := not_subset.mp hS
  apply avg_zero_of_flip i
  intro x
  have he : f (flip i x) = f x := by
    apply hf
    intro j hj
    have hn : j ≠ i := fun eq => hnot (eq ▸ hj)
    simp [flip, Function.update_of_ne hn]
  rw [he]
  simp [chi_flip, hi]


theorem avg_mul_eq (f g : Cube V → ℝ) :
    avg (fun x => f x * g x) = ∑ S, coeff f S * coeff g S := by
  unfold avg
  calc
    (∑ x, f x * g x) / Fintype.card (Cube V) =
        (∑ x, (∑ S, coeff f S * chi S x) * g x) / Fintype.card (Cube V) := by
          simp_rw [expansion]
    _ = (∑ S, coeff f S * ∑ x, g x * chi S x) / Fintype.card (Cube V) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      apply sum_congr rfl
      intro S _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply sum_congr rfl
      intro S _
      change (coeff f S * ∑ x, g x * chi S x) * _ =
        coeff f S * ((∑ x, g x * chi S x) / _)
      rw [div_eq_mul_inv, mul_assoc]

def variance (f : Cube V → ℝ) : ℝ := avg (fun x => (f x)^2) - (avg f)^2

@[simp] theorem coeff_empty (f : Cube V → ℝ) : coeff f ∅ = avg f := by
  simp [coeff, chi]

theorem variance_eq (f : Cube V → ℝ) :
    variance f = ∑ S ∈ (univ : Finset (Finset V)).erase ∅, (coeff f S)^2 := by
  classical
  unfold variance
  simp_rw [pow_two]
  rw [avg_mul_eq, ← sum_erase_add _ _ (mem_univ (∅ : Finset V))]
  simp

theorem coeff_sum {I : Type*} [Fintype I] (f : I → Cube V → ℝ) (S : Finset V) :
    coeff (fun x => ∑ i, f i x) S = ∑ i, coeff (f i) S := by
  unfold coeff avg
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [div_eq_mul_inv, sum_mul]

#print axioms Spillover.chi_orthogonal
#print axioms Spillover.expansion
#print axioms Spillover.coeff_vanish
#print axioms Spillover.variance_eq
#print axioms Spillover.coeff_sum
end Spillover
