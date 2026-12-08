import Smooth
import Mathlib.Algebra.Order.Group.MinMax

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer

def anchorValue (B : ℕ) (y : ℕ → ℝ) (r : ℕ) := if anchor r ≤ B then y (anchor r) else 0

def breakpoint (B : ℕ) (y : ℕ → ℝ) (r : ℕ) := max (anchorValue B y r) (y r/400)

lemma breakpoint_floor (B : ℕ) (y : ℕ → ℝ) (r : ℕ) : y r/400 ≤ breakpoint B y r :=
  le_max_right _ _

lemma breakpoint_anti {B : ℕ} {y : ℕ → ℝ} (ha : Antitone y) (hp : ∀ i, 0 ≤ y i) :
    Antitone (breakpoint B y) := by
  intro i j hij
  unfold breakpoint
  apply max_le_max _ (div_le_div_of_nonneg_right (ha hij) (by norm_num))
  unfold anchorValue
  by_cases hj : anchor j ≤ B
  · rw [if_pos hj, if_pos ((anchor_strict.monotone hij).trans hj)]
    exact ha (anchor_strict.monotone hij)
  · rw [if_neg hj]
    split_ifs
    · exact hp _
    · rfl

def absRank (B : ℕ) (a b : ℕ → ℝ) := ∑ i ∈ range B, |a (i+1)-b (i+1)|

theorem anchor_error {B : ℕ} (a b : ℕ → ℝ) :
    (∑ i ∈ range B, |anchorValue B a (i+1)-anchorValue B b (i+1)|) ≤ absRank B a b := by
  let s := (range B).filter (fun i => anchor (i+1) ≤ B)
  let fn := fun i : ℕ => anchor (i+1)-1
  have hp (i : ℕ) : 1 ≤ anchor (i+1) := (by omega : 1 ≤ i+1).trans (anchor_ge _)
  have hsubset : s.image fn ⊆ range B := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hk := (mem_filter.mp hj).2
    exact mem_range.mpr (by dsimp [fn]; have hh := hp j; omega)
  have hInj : (↑s : Set ℕ).InjOn fn := by
    intro i hi j hj hh
    change anchor (i+1)-1 = anchor (j+1)-1 at hh
    have h₁ := hp i
    have h₂ := hp j
    have h₃ := anchor_strict.injective (show anchor (i+1) = anchor (j+1) by omega)
    omega
  calc
    _ = ∑ i ∈ s.image fn, |a (i+1)-b (i+1)| := by
      rw [sum_image hInj]
      unfold s
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      have hh : fn i+1 = anchor (i+1) := by dsimp [fn]; have h := hp i; omega
      rw [hh]
      unfold anchorValue
      split_ifs <;> simp
    _ ≤ _ := by
      unfold absRank
      exact sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => abs_nonneg _)

theorem breakpoint_error {B : ℕ} (a b : ℕ → ℝ) :
    (∑ i ∈ range B, |breakpoint B a (i+1)-breakpoint B b (i+1)|) ≤
      (401/400)*absRank B a b := by
  have hh (i : ℕ) : |breakpoint B a (i+1)-breakpoint B b (i+1)| ≤
      |anchorValue B a (i+1)-anchorValue B b (i+1)| + (1/400)*|a (i+1)-b (i+1)| := by
    unfold breakpoint
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    have h : |a (i+1)/400-b (i+1)/400| = (1/400)*|a (i+1)-b (i+1)| := by
      rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0:ℝ)≤400)]
      ring
    rw [h]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (abs_nonneg _))
  apply (sum_le_sum (fun i (_ : i ∈ range B) => hh i)).trans
  rw [sum_add_distrib, ← mul_sum]
  have h := anchor_error (B := B) a b
  unfold absRank at *
  linarith

#print axioms breakpoint_anti
#print axioms breakpoint_error
end RankTransfer
