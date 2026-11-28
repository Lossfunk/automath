import CouplingAudit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

noncomputable section
open scoped BigOperators
namespace Leaderboard

def coin (L : ℝ) (b : Bool) : ℝ := if b then L else 1-L

def flagWeight {U : Type*} [Fintype U] [DecidableEq U] (L : ℝ) (f : U → Bool) : ℝ :=
  ∏ u, coin L (f u)

theorem flagWeight_nonneg {U : Type*} [Fintype U] [DecidableEq U] {L : ℝ} (hL : 0 ≤ L) (h1 : L ≤ 1)
    (f : U → Bool) : 0 ≤ flagWeight L f := by
  apply Finset.prod_nonneg
  intro u _
  cases he : f u <;> simp [coin, he, hL, sub_nonneg.mpr h1]

theorem sum_coin (L : ℝ) : (∑ b : Bool, coin L b) = 1 := by
  rw [Fintype.sum_bool]
  simp [coin]

theorem flagWeight_sum {U : Type*} [Fintype U] [DecidableEq U] (L : ℝ) :
    (∑ f : U → Bool, flagWeight L f) = 1 := by
  classical
  unfold flagWeight
  rw [← Fintype.prod_sum]
  simp only [sum_coin, Finset.prod_const_one]

def coinForce (L : ℝ) (forced b : Bool) : ℝ :=
  if forced && b then 0 else coin L b

theorem sum_coinForce (L : ℝ) (forced : Bool) :
    (∑ b : Bool, coinForce L forced b) = if forced then 1-L else 1 := by
  rw [Fintype.sum_bool]
  cases forced <;> simp [coinForce, coin]

/-- Exact probability that every independently sampled flag on a specified set is false. -/
theorem all_false_mass {U : Type*} [Fintype U] [DecidableEq U] (L : ℝ) (t : Finset U) :
    eventMass (flagWeight L) (fun f => ∀ u ∈ t, f u = false) = (1-L)^t.card := by
  classical
  unfold eventMass
  calc
    _ = ∑ f : U → Bool, ∏ u, coinForce L (decide (u ∈ t)) (f u) := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases h : ∀ u ∈ t, f u = false
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro u _
        by_cases hu : u ∈ t
        · simp [coinForce, hu, h u hu]
        · simp [coinForce, hu]
      · rw [if_neg h]
        push_neg at h
        obtain ⟨u, hu, hf⟩ := h
        cases he : f u
        · exact (hf he).elim
        · symm
          apply Finset.prod_eq_zero (Finset.mem_univ u)
          simp [coinForce, hu, he]
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp only [sum_coinForce, decide_eq_true_eq]
      rw [Finset.prod_ite]
      simp

def coinForceTrue (L : ℝ) (forced b : Bool) : ℝ :=
  if forced && !b then 0 else coin L b

theorem sum_coinForceTrue (L : ℝ) (forced : Bool) :
    (∑ b : Bool, coinForceTrue L forced b) = if forced then L else 1 := by
  rw [Fintype.sum_bool]
  cases forced <;> simp [coinForceTrue, coin]

/-- Exact probability that every independently sampled flag on a specified set is true. -/
theorem all_true_mass {U : Type*} [Fintype U] [DecidableEq U] (L : ℝ) (t : Finset U) :
    eventMass (flagWeight L) (fun f => ∀ u ∈ t, f u = true) = L^t.card := by
  classical
  unfold eventMass
  calc
    _ = ∑ f : U → Bool, ∏ u, coinForceTrue L (decide (u ∈ t)) (f u) := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases h : ∀ u ∈ t, f u = true
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro u _
        by_cases hu : u ∈ t
        · simp [coinForceTrue, hu, h u hu]
        · simp [coinForceTrue, hu]
      · rw [if_neg h]
        push_neg at h
        obtain ⟨u, hu, hf⟩ := h
        cases he : f u
        · symm
          apply Finset.prod_eq_zero (Finset.mem_univ u)
          simp [coinForceTrue, hu, he]
        · exact (hf he).elim
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp only [sum_coinForceTrue, decide_eq_true_eq]
      rw [Finset.prod_ite]
      simp

theorem bernoulli_lower {L : ℝ} (hL : 0 ≤ L) (h1 : L ≤ 1) (n : ℕ) :
    1 - L*(n:ℝ) ≤ (1-L)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have hstep := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
      have hsq : 0 ≤ L*L*(n:ℝ) := by positivity
      linarith only [hstep, hsq]

end Leaderboard
#print axioms Leaderboard.all_false_mass
