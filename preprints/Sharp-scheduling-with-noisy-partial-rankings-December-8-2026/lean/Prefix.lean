import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators
namespace RankTransfer

def anchor (r : ℕ) : ℕ := 3*r/2

def cut (n r : ℕ) := min n (anchor r)

lemma anchor_ge (r : ℕ) : r ≤ anchor r := by unfold anchor; omega
lemma anchor_strict : StrictMono anchor := by
  intro r s hrs
  unfold anchor
  omega

lemma cut_ge {n r : ℕ} (h : r ≤ n) : r ≤ cut n r := le_min h (anchor_ge r)

lemma cut_upper (n r : ℕ) : 2*(cut n r : ℝ) ≤ 3*(r : ℝ) := by
  have h : 2*cut n r ≤ 3*r := by
    unfold cut anchor
    have hl := min_le_right n (3*r/2)
    omega
  exact_mod_cast h

lemma compare_cut {m l r : ℕ} (hl : l ≤ m) (hpos : 0 < l) : cut m r < l ↔ r ≤ (2*l-1)/3 := by
  unfold cut anchor
  omega

-- Counts/bounds used by the layer decomposition.
lemma sum_cut_upper (n l : ℕ) :
    (∑ i ∈ range l, (cut n (i+1) : ℝ)) ≤ 3*(l:ℝ)*((l:ℝ)+1)/4 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    push_cast
    have h := cut_upper n (l+1)
    push_cast at h
    nlinarith

lemma cut_prefix_card {n B l : ℕ} (hl : l ≤ n) (hpos : 0 < l) :
    3*(((range B).filter (fun i => cut n (i+1) < l)).card : ℝ) ≤ 2*(l:ℝ)-1 := by
  have hsub : (range B).filter (fun i => cut n (i+1) < l) ⊆ range ((2*l-1)/3) := by
    intro i hi
    exact mem_range.mpr (by
      have h := (compare_cut (r := i+1) hl hpos).1 (mem_filter.mp hi).2
      omega)
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  have hh : 3*((range B).filter (fun i => cut n (i+1) < l)).card + 1 ≤ 2*l := by
    omega
  have hcast : 3*(((range B).filter (fun i => cut n (i+1) < l)).card : ℝ)+1 ≤ 2*(l:ℝ) := by
    exact_mod_cast hh
  linarith

lemma prefix_small {l A N : ℝ} (hl : 0 ≤ l)
    (hA : A ≤ 3*l*(l+1)/4) (hN : 3*N ≤ 2*l-1) :
    A-l+l*N ≤ (17/12)*l*(l-1)+(5/6)*l := by
  nlinarith [mul_nonneg hl (show 0 ≤ 2*l-1-3*N by linarith)]

lemma prefix_last {l A N : ℝ} (hl : 1 ≤ l)
    (hA : A ≤ 3*(l-1)*l/4) (hN : 3*N ≤ 2*l-1) :
    A+l*N ≤ (17/12)*l*(l-1)+(5/6)*l := by
  nlinarith [mul_nonneg (show 0≤l by linarith) (show 0 ≤ 2*l-1-3*N by linarith)]

def prefixCert (B l : ℕ) : ℝ :=
  (∑ i ∈ range (min B l), (cut (B+1) (i+1) : ℝ)) -
    (if l ≤ B then (l:ℝ) else 0) +
    (l:ℝ)*(((range B).filter (fun i => cut (B+1) (i+1) < l)).card : ℝ)

theorem prefix_bound {B l : ℕ} (hl : l ≤ B+1) :
    prefixCert B l ≤ (17/12)*(l:ℝ)*((l:ℝ)-1)+(5/6)*(l:ℝ) := by
  by_cases h0 : l = 0
  · simp [h0, prefixCert]
  unfold prefixCert
  have hh := cut_prefix_card (B := B) hl (Nat.pos_of_ne_zero h0)
  by_cases hsmall : l ≤ B
  · rw [min_eq_right hsmall, if_pos hsmall]
    exact prefix_small (by positivity) (sum_cut_upper _ _) hh
  · have he : l = B+1 := by omega
    rw [min_eq_left (by omega), if_neg hsmall, sub_zero]
    apply prefix_last (by exact_mod_cast (Nat.pos_of_ne_zero h0))
    · have h := sum_cut_upper (B+1) B
      rw [he]
      push_cast
      convert h using 1 <;> ring
    · exact hh

lemma constants (P D T J : ℝ)
    (hT : T ≤ (17/12)*P+(5/6)*D) (hJ : J ≤ (1/20)*(P+D)) :
    (51/50)*(T+J) ≤ (187/125)*P+(901/1000)*D := by
  linarith

#print axioms anchor_strict
#print axioms prefix_bound
#print axioms constants
end RankTransfer
