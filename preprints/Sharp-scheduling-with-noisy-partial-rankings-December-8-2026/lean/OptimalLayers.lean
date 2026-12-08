import OptimalPrefix

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.Optimal

def alt (m r : ℕ) := optCut m (r-1)
@[simp] lemma alt_succ (m i : ℕ) : alt m (i+1) = optCut m i := by simp [alt]
lemma cut_ge {m r : ℕ} (hr : r ≤ m) : r ≤ alt m r := by
  unfold alt optCut
  apply le_min hr
  have h := shift_ge (r-1)
  omega

def layer (l i : ℕ) : ℝ := if i ≤ l then 1 else 0

def row (m r : ℕ) (b : ℕ → ℝ) : ℝ :=
  let s := alt m r
  (r:ℝ)*b (r+1)+((s:ℝ)-(r:ℝ))*b r+
  (s:ℝ)*b (s+1)+∑ j ∈ range (m-s), b (s+j+1)

def cert (B : ℕ) (b : ℕ → ℝ) := ∑ i ∈ range B, row (B+1) (i+1) b

lemma cut_le (m r : ℕ) : alt m r ≤ m := min_le_left _ _

lemma layer_tail {m l s : ℕ} (hl : l ≤ m) :
    (∑ j ∈ range (m-s), layer l (s+j+1)) = (l-s : ℕ) := by
  unfold layer
  have he : ((range (m-s)).filter (fun j => s+j+1 ≤ l)) = range (l-s) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, he]
  simp

lemma row_layer {m r l : ℕ} (hl : l ≤ m) (hr : r ≤ m) :
    row m r (layer l) =
      (if r ≤ l then (alt m r:ℝ) else 0) -
      (if r = l then (l:ℝ) else 0) +
      (if alt m r < l then (l:ℝ) else 0) := by
  rw [row, layer_tail hl]
  have hge := cut_ge hr
  generalize hs : alt m r = s at *
  unfold layer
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

lemma cert_layer (B l : ℕ) (hl : 0 < l) (hl' : l ≤ B+1) :
    cert B (layer l) = optCert B l := by
  unfold cert optCert
  have hrows :
      ∀ i ∈ range B, row (B+1) (i+1) (layer l) =
        (if i+1 ≤ l then (alt (B+1) (i+1):ℝ) else 0) -
        (if i+1 = l then (l:ℝ) else 0) +
        (if alt (B+1) (i+1) < l then (l:ℝ) else 0) :=
    fun _ hi => row_layer hl' (by have h := mem_range.mp hi; omega)
  rw [sum_congr rfl hrows, sum_add_distrib, sum_sub_distrib]
  simp only [alt_succ]
  have h₁ : ((range B).filter (fun i => i+1 ≤ l)) = range (min B l) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have h₂ : (∑ i ∈ range B, if i+1 = l then (l:ℝ) else 0) =
      if l ≤ B then (l:ℝ) else 0 := by
    by_cases hv : l ≤ B
    · rw [if_pos hv, sum_eq_single (l-1)]
      · have h : l-1+1=l := by omega
        simp [h]
      · intro i _ hi
        exact if_neg (by omega)
      · intro hh
        exact False.elim (hh (mem_range.mpr (by omega)))
    · rw [if_neg hv]
      apply sum_eq_zero
      intro i hi
      exact if_neg (by have h := mem_range.mp hi; omega)
  rw [← sum_filter, h₁, h₂, ← sum_filter]
  simp [mul_comm]

#print axioms row_layer
#print axioms cert_layer
end RankTransfer.Optimal
