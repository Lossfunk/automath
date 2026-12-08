import BinaryDeficit
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
open scoped BigOperators
namespace RankTransfer.NoisyOrdinal

lemma longs_mono (b : ℕ → Bool) : Monotone (fun n => n-C b n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [C_succ]
  split_ifs <;> omega

lemma C_parts (b : ℕ → Bool) {n d : ℕ} (hd : d ≤ n) :
    C b n = C b d + ∑ j ∈ range (n-d), if b (d+j) then 1 else 0 := by
  unfold C
  conv_lhs => rw [show n = d+(n-d) by omega, sum_range_add]

theorem prefix_rectangle (b : ℕ → Bool) {n d : ℕ} (hd : d ≤ n) :
    (d-C b d)*(C b n-C b d) ≤ binInv b n := by
  have hc := C_parts b hd
  have htail : C b n-C b d = ∑ j ∈ range (n-d), if b (d+j) then 1 else 0 := by
    omega
  rw [htail,mul_sum]
  have he : binInv b n = binInv b d +
      ∑ j ∈ range (n-d), if b (d+j) then (d+j)-C b (d+j) else 0 := by
    unfold binInv
    conv_lhs => rw [show n=d+(n-d) by omega,sum_range_add]
  rw [he]
  apply le_trans _ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro j _
  by_cases hb : b (d+j)=true
  · simpa [hb] using longs_mono b (show d≤d+j by omega)
  · simp [hb]

-- Last position P with eligible nominal threshold, starting at arbitrary
-- positive index; validate cardinal bound using an explicit finite injection.
theorem count_by_last {A : Finset ℕ} {H W P : ℕ}
    (hr : ∀ i∈A, i≤P) (hprod : ∀ i∈A, H*(P+1-i)≤6*W) :
    H*A.card ≤ 6*W := by
  by_cases h0 : A.Nonempty
  · let a := A.min' h0
    have ha : a∈A := min'_mem _ _
    have hsub : A ⊆ (range (P+1-a)).map
        (⟨(fun x : ℕ => a+x),by intro x y hh; dsimp at hh; omega⟩ : ℕ ↪ ℕ) := by
      intro i hi
      have hm : a≤i := min'_le _ _ hi
      have hp := hr i hi
      rw [mem_map]
      exact ⟨i-a,mem_range.mpr (by omega),by dsimp; omega⟩
    have hc := card_le_card hsub
    rw [card_map,card_range] at hc
    exact (Nat.mul_le_mul_left H hc).trans (hprod a ha)
  · simp [not_nonempty_iff_eq_empty.mp h0]

-- Encapsulates the per-threshold rank geometry. Positions are numbered from 1.
-- The assumptions h_rank package properties of s(r) and retain no size input.
theorem clock_threshold_bound (b : ℕ → Bool) {n H P : ℕ} (A : Finset ℕ)
    (hH : H = n-C b n)
    (hpos : ∀ i∈A, 1≤i ∧ i≤P ∧ i-1≤n)
    (h_rank : ∀ i∈A, ∃ h, 0<h ∧ C b (i-1)<h ∧
        h+(P-i)≤C b n ∧ H≤6*(i-h) ∧ h≤i) :
    H*A.card ≤ 6*binInv b n := by
  apply count_by_last (fun i hi => (hpos i hi).2.1)
  intro i hi
  obtain ⟨hip,hir,hin⟩ := hpos i hi
  obtain ⟨h,hh,hs,hq,hk,hi'⟩ := h_rank i hi
  have hlong : i-h≤i-1-C b (i-1) := by omega
  have hshort : P+1-i≤C b n-C b (i-1) := by omega
  have hmul := Nat.mul_le_mul hlong hshort
  have hrect := prefix_rectangle b hin
  have hmul₂ := Nat.mul_le_mul_right (P+1-i) hk
  exact hmul₂.trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 6 (hmul.trans hrect))

#print axioms prefix_rectangle
#print axioms clock_threshold_bound
end RankTransfer.NoisyOrdinal
