import Raise
import Mathlib.Algebra.BigOperators.Fin

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer

def diagonalMass (m : ℕ) (b : ℕ → ℝ) : ℝ := ∑ i ∈ range m, b (i+1)
def orderedMass (m : ℕ) (b : ℕ → ℝ) : ℝ := ∑ i ∈ range m, (2*(i:ℝ))*b (i+1)

lemma envelope_eq (m : ℕ) (b : ℕ → ℝ) :
    envelope m b = (17/12)*orderedMass m b+(5/6)*diagonalMass m b := by
  unfold envelope orderedMass diagonalMass
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma cross_as_range (m : ℕ) (a b : ℕ → ℝ) :
    cross (fun i : Fin m => a i.val) (fun i : Fin m => b i.val) =
      ∑ i ∈ range m, ∑ j ∈ range m, min (a i) (b j) := by
  unfold cross
  have h (i : Fin m) :
      (∑ j : Fin m, min (a i.val) (b j.val)) =
        ∑ j ∈ range m, min (a i.val) (b j) :=
    Fin.sum_univ_eq_sum_range (fun j => min (a i.val) (b j)) m
  simp_rw [h]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range m, min (a i) (b j)) m

lemma cross_eq_sorted (m : ℕ) (b : ℕ → ℝ)
    (h : ∀ i j, i ≤ j → j < m → b (j+1) ≤ b (i+1)) :
    cross (fun i : Fin m => b (i.val+1)) (fun i => b (i.val+1)) =
      orderedMass m b + diagonalMass m b := by
  rw [cross_as_range m (fun i => b (i+1)) (fun i => b (i+1))]
  unfold orderedMass diagonalMass
  induction m with
  | zero => simp
  | succ m ih =>
    have hl : (∑ i ∈ range m, min (b (i+1)) (b (m+1))) = (m:ℝ)*b (m+1) := by
      calc
        _ = ∑ _ ∈ range m, b (m+1) := by
          apply sum_congr rfl
          intro i hi
          have h' := mem_range.mp hi
          exact min_eq_right (h i m h'.le (by omega))
        _ = _ := by simp [nsmul_eq_mul]
    have hr : (∑ i ∈ range m, min (b (m+1)) (b (i+1))) = (m:ℝ)*b (m+1) := by
      simpa only [min_comm (b (m+1))] using hl
    simp_rw [sum_range_succ, sum_add_distrib]
    rw [hl,hr,min_self,ih (fun i j hij hj => h i j hij (by omega))]
    push_cast
    ring

theorem floor_all_deletions {B : ℕ} (b : ℕ → ℝ)
    (hb : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ B+2 → b j ≤ b i)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ B+2 → 0 ≤ b i) :
    (∑ i ∈ range B, ∑ j ∈ range (B+1),
      min (deleted b (j+1) (i+1)/400) (b (j+1))) ≤
      (orderedMass (B+1) b+diagonalMass (B+1) b)/20 := by
  rw [sum_comm]
  have h : (∑ j ∈ range (B+1), ∑ i ∈ range B,
      min (deleted b (j+1) (i+1)/400) (b (j+1))) ≤
      ∑ j ∈ range (B+1), ∑ i ∈ range (B+1), min (b (i+1)/400) (b (j+1)) := by
    apply sum_le_sum
    intro j hj
    exact floor_row_le b (fun i h₁ h₂ => hp i h₁ (by omega)) (mem_range.mp hj)
  apply h.trans
  rw [sum_comm]
  have hk := floor_cross (fun i : Fin (B+1) => b (i.val+1))
    (fun i => hp (i.val+1) (by omega) (by have h := i.isLt; omega))
  rw [cross_as_range (B+1) (fun i => b (i+1)/400) (fun i => b (i+1)), cross_eq_sorted] at hk
  · exact hk
  · intro i j hij hj
    exact hb (i+1) (j+1) (by omega) (by omega) (by omega)

def raisedCost (m : ℕ) (b : ℕ → ℝ) (x : ℝ) (r j : ℕ) : ℝ :=
  mixed (deleted b j r) (b j)
    (x*max (deleted b j (cut m r)) (deleted b j r/400))

theorem local_bound {B : ℕ} (b : ℕ → ℝ) {x : ℝ}
    (hz : b (B+2) = 0)
    (hb : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ B+2 → b j ≤ b i)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ B+2 → 0 ≤ b i) (hx : 1 ≤ x) (hx' : x ≤ 51/50) :
    (∑ i ∈ range B, ∑ j ∈ range (B+1), raisedCost (B+1) b x (i+1) (j+1)) ≤
      (187/125)*orderedMass (B+1) b+(901/1000)*diagonalMass (B+1) b := by
  have h₁ := delete_envelope B b hz hb hp
  rw [envelope_eq] at h₁
  have h₂ := floor_all_deletions b hb hp
  apply le_trans _ (alpha_beta _ _ _ _ h₁ h₂)
  simp only [mul_add,mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hii := mem_range.mp hi
  apply sum_le_sum
  intro j hj
  have hjj := mem_range.mp hj
  have hs := cut_ge (r := i+1) (n := B+1) (by omega)
  have hs' := cut_le (B+1) (i+1)
  have ha : 0 ≤ deleted b (j+1) (i+1) := by
    unfold deleted
    split_ifs <;> apply hp <;> omega
  have hz' : 0 ≤ deleted b (j+1) (cut (B+1) (i+1)) := by
    unfold deleted
    split_ifs <;> apply hp <;> omega
  unfold raisedCost
  have h := raised_mixed ha (hp (j+1) (by omega) (by omega)) hz' hx hx'
  linarith

#print axioms local_bound
end RankTransfer
