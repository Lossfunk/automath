import OrdinalPrefix
import OptimalLift
import Delete

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.Ordinal
open RankTransfer RankTransfer.Optimal

def capped (m : ℕ) (rr : Bool) (i : ℕ) := min m (rawCut rr i)

lemma raw_ge (rr : Bool) (i : ℕ) : i+1≤rawCut rr i := by
  match i with
  | 0 => cases rr <;> decide
  | 1 => cases rr <;> decide
  | 2 => cases rr <;> decide
  | i+3 =>
    change (i+3)+1≤sNat (i+3)
    rw [sNat_eq]
    exact shift_ge _

lemma cap_ge (rr : Bool) {m i : ℕ} (hi : i+1≤m) : i+1≤capped m rr i :=
  le_min hi (raw_ge rr i)

def ul (l r s : ℕ) : ℝ :=
  (if r ≤ l then (s:ℝ) else 0) -
  (if r = l then (l:ℝ) else 0) + (if s<l then (l:ℝ) else 0)

lemma upper_layer {m r s l : ℕ} (hl : l≤m) (hge : r≤s) (hs : s≤m) :
    (∑ j ∈ range m, upper (RankTransfer.Optimal.layer l) r s (j+1)) = ul l r s := by
  rw [upper_sum hge hs, RankTransfer.Optimal.layer_tail hl]
  unfold ul RankTransfer.Optimal.layer
  have h1 : r+1 ≤ l ↔ r < l := by omega
  have h2 : s+1 ≤ l ↔ s < l := by omega
  simp only [h1,h2]
  rcases lt_trichotomy r l with h|rfl|h
  · rw [if_pos h, if_pos h.le, if_neg h.ne]
    by_cases hs' : s < l
    · rw [if_pos hs', Nat.cast_sub hs'.le]; simp [h.le,hs']
    · rw [if_neg hs', Nat.sub_eq_zero_of_le (not_lt.mp hs')]; simp [h.le,hs']
  · simp [not_lt_of_ge hge, Nat.sub_eq_zero_of_le hge]
  · have he : l ≤ s := h.le.trans hge
    rw [if_neg (not_lt_of_ge h.le), if_neg (not_le.mpr h), if_neg h.ne',
        if_neg (not_lt_of_ge he), Nat.sub_eq_zero_of_le he]
    simp [not_le.mpr h,not_lt.mpr he]

lemma ul_nonneg {l r s : ℕ} (hs : r≤s) : 0≤ul l r s := by
  unfold ul
  by_cases he : r=l
  · subst l
    rw [if_pos le_rfl,if_pos rfl,if_neg (not_lt.mpr hs)]
    linarith [show (r:ℝ)≤s by exact_mod_cast hs]
  · rw [if_neg he]
    split_ifs <;> linarith [Nat.cast_nonneg (α:=ℝ) s,Nat.cast_nonneg (α:=ℝ) l]

lemma ul_zero {l r s : ℕ} (hr : l<r) (hs : r≤s) : ul l r s=0 := by
  simp [ul, not_le.mpr hr, Nat.ne_of_gt hr, not_lt_of_ge (hr.le.trans hs)]

lemma ul_cap {m l i : ℕ} (hl : l≤m) (rr : Bool) :
    ul l (i+1) (capped m rr i) ≤ ul l (i+1) (rawCut rr i) := by
  unfold ul capped
  simp only [min_lt_iff, show ¬m<l by omega, false_or]
  by_cases h : i+1≤l
  · have hm : ((min m (rawCut rr i):ℕ):ℝ) ≤ (rawCut rr i:ℝ) := by exact_mod_cast min_le_right m (rawCut rr i)
    simp only [if_pos h]
    linarith
  · simp only [if_neg h, le_refl]

lemma raw_sum (rr : Bool) (l : ℕ) :
    (∑ i ∈ range l, ul l (i+1) (rawCut rr i)) =
    ∑ i ∈ range l, (rawRow rr l i:ℝ) := by
  by_cases h : l=0
  · simp [h]
  have hrow : (∑ i ∈ range l, ul l (i+1) (rawCut rr i)) =
      ∑ i ∈ range l, ((rawRow rr l i:ℝ)+1-(if i+1=l then (l:ℝ) else 0)) := by
    apply sum_congr rfl
    intro i hi
    have hle := mem_range.mp hi
    have hc0 : 1 ≤ i + 1 := by omega
    have hc : 1 ≤ rawCut rr i := hc0.trans (raw_ge rr i)
    unfold ul rawRow
    push_cast [Nat.cast_sub hc]
    rw [if_pos (show i+1≤l by omega)]
    split_ifs <;> ring
  rw [hrow,sum_sub_distrib,sum_add_distrib]
  have he : (∑ i ∈ range l, if i+1=l then (l:ℝ) else 0) = l := by
    rw [sum_eq_single (l-1)]
    · simp [show l-1+1=l by omega]
    · intro i _ hi
      exact if_neg (by omega)
    · intro hh
      exact False.elim (hh (mem_range.mpr (by omega)))
  rw [he]
  simp

lemma capped_sum {B l : ℕ} (hl : l≤B+1) (rr : Bool) :
    (∑ i ∈ range B, ul l (i+1) (capped (B+1) rr i)) ≤
      ∑ i ∈ range l, (rawRow rr l i:ℝ) := by
  rw [←raw_sum]
  apply le_trans (sum_le_sum fun i _ => ul_cap hl rr)
  by_cases h : B≤l
  · apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_range.mpr ((mem_range.mp hi).trans_le h)
    · intro i hi hj
      exact ul_nonneg (raw_ge rr i)
  · apply le_of_eq
    symm
    apply sum_subset
    · intro i hi
      exact mem_range.mpr ((mem_range.mp hi).trans (by omega))
    · intro i hi hj
      exact ul_zero (by have h := not_lt.mp (mt mem_range.mpr hj); omega) (raw_ge rr i)

def ordExtra (b : ℕ → ℝ) := b 2+b 3
def DeletionCert (B : ℕ) (b : ℕ → ℝ) : ℝ :=
  (3*(∑ i ∈ range B, ∑ j ∈ range (B+1), upper b (i+1) (capped (B+1) true i) (j+1))+
   13*(∑ i ∈ range B, ∑ j ∈ range (B+1), upper b (i+1) (capped (B+1) false i) (j+1))+
   3*ordExtra b)/16

lemma extra_layer (l : ℕ) : ordExtra (RankTransfer.Optimal.layer l) = extra l := by
  unfold ordExtra RankTransfer.Optimal.layer extra
  by_cases h : 3≤l
  · have h2 : 2≤l := by omega
    norm_num [h,h2,min_eq_right h]
  · interval_cases l <;> norm_num

lemma deletion_layer {B l : ℕ} (hl : l≤B+1) :
    DeletionCert B (RankTransfer.Optimal.layer l) ≤ RankTransfer.Optimal.envelope (B+1) (RankTransfer.Optimal.layer l) := by
  rw [RankTransfer.Optimal.envelope_layer _ _ hl]
  -- Use direct comparison to the weighted integer certificate.
  have hs (rr : Bool) :
      (∑ i ∈ range B, ∑ j ∈ range (B+1), upper (RankTransfer.Optimal.layer l) (i+1) (capped (B+1) rr i) (j+1)) ≤
      ∑ i ∈ range l, (rawRow rr l i:ℝ) := by
    apply le_trans _ (capped_sum hl rr)
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    exact upper_layer hl (cap_ge rr (by have h := mem_range.mp hi; omega)) (min_le_left _ _)
  have h := ordinal_prefix l
  unfold prefix16 at h
  push_cast at h
  rw [sum_add_distrib, ←mul_sum, ←mul_sum] at h
  simp only [DeletionCert, extra_layer] at *
  linarith [hs true,hs false]

#print axioms deletion_layer
end RankTransfer.Ordinal
