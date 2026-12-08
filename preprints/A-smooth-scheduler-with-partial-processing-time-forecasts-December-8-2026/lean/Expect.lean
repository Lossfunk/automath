import Sampling
import Local

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer

variable {α : Type} [DecidableEq α]

def singletonTotal (s : Finset α) (c : α → ℝ) : ℝ := ∑ i ∈ s, c i
def orderedTotal (s : Finset α) (p : α → α → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, p i j

lemma event_sum {ι : Type} (s : Finset ι) (P : ι → Prop) [DecidablePred P] (v : ℝ) :
    (∑ i ∈ s, if P i then v else 0) = ((s.filter P).card : ℝ)*v := by
  rw [← sum_filter]
  simp [nsmul_eq_mul]

theorem sum_singletonTotal (s : Finset α) (c : α → ℝ) (B : ℕ) :
    (∑ T ∈ s.powersetCard (B+1), singletonTotal T c) =
       ((s.card-1).choose B : ℝ)*singletonTotal s c := by
  unfold singletonTotal
  calc
    _ = ∑ T ∈ s.powersetCard (B+1), ∑ i ∈ s, if i ∈ T then c i else 0 := by
      apply sum_congr rfl
      intro T hT
      rw [← sum_filter]
      congr 1
      ext i
      exact ⟨fun hi => mem_filter.mpr ⟨(mem_powersetCard.mp hT).1 hi,hi⟩,
        fun hi => (mem_filter.mp hi).2⟩
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [event_sum,one_member_count hi]

lemma orderedTotal_indicator {s T : Finset α} (h : T ⊆ s) (p : α → α → ℝ) :
    orderedTotal T p = ∑ i ∈ s, ∑ j ∈ s.erase i,
      if i ∈ T ∧ j ∈ T then p i j else 0 := by
  unfold orderedTotal
  have hi (i : α) : (∑ j ∈ s.erase i, if i ∈ T ∧ j ∈ T then p i j else 0) =
      if i ∈ T then ∑ j ∈ T.erase i, p i j else 0 := by
    by_cases ht : i ∈ T
    · simp only [ht,true_and,if_true]
      rw [← sum_filter]
      congr 1
      ext j
      constructor
      · intro hj
        exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
      · intro hj
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hj).1,h (mem_erase.mp hj).2⟩,
          (mem_erase.mp hj).2⟩
    · simp [ht]
  simp_rw [hi]
  rw [← sum_filter]
  congr 1
  ext i
  exact ⟨fun hi => mem_filter.mpr ⟨h hi,hi⟩,fun hi => (mem_filter.mp hi).2⟩

theorem sum_orderedTotal (s : Finset α) (p : α → α → ℝ) (B : ℕ) :
    (∑ T ∈ s.powersetCard (B+2), orderedTotal T p) =
      ((s.card-2).choose B : ℝ)*orderedTotal s p := by
  calc
    _ = ∑ T ∈ s.powersetCard (B+2), ∑ i ∈ s, ∑ j ∈ s.erase i,
        if i ∈ T ∧ j ∈ T then p i j else 0 := by
      apply sum_congr rfl
      intro T hT
      exact orderedTotal_indicator (mem_powersetCard.mp hT).1 p
    _ = _ := by
      rw [sum_comm]
      unfold orderedTotal
      simp only [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_erase.mp hj
      rw [event_sum,two_members_count hi hj'.2 (Ne.symm hj'.1)]

theorem mixed_total_bound (s : Finset α) (B : ℕ) (c : α → ℝ) (p : α → α → ℝ)
    (f : Finset α → α → ℝ)
    (h : ∀ T ∈ s.powersetCard (B+2), (∑ j ∈ T, f T j) ≤
      (187/125)*orderedTotal T p+(901/1000)*singletonTotal T c) :
    (∑ I ∈ s.powersetCard (B+1), ∑ j ∈ s \ I, f (insert j I) j) ≤
      (187/125)*((s.card-2).choose B : ℝ)*orderedTotal s p+
      (901/1000)*((s.card-1).choose (B+1) : ℝ)*singletonTotal s c := by
  rw [deletion_double_count]
  calc
    _ ≤ ∑ T ∈ s.powersetCard (B+2), ((187/125)*orderedTotal T p+(901/1000)*singletonTotal T c) :=
      sum_le_sum h
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_orderedTotal, sum_singletonTotal]
      ring

#print axioms mixed_total_bound
end RankTransfer
