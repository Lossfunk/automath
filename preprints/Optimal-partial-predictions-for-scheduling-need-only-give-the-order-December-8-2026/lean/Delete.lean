import Lift

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer

def deleted (b : ℕ → ℝ) (j r : ℕ) := if j ≤ r then b (r+1) else b r
def mixed (a b z : ℝ) : ℝ := (if z < b then a else 0) + min z b

def upper (b : ℕ → ℝ) (r s j : ℕ) : ℝ :=
  if j ≤ r then b (r+1)+b (s+1) else if j ≤ s then b r+b (s+1) else b j

lemma mixed_le_upper {m r s j : ℕ} {b : ℕ → ℝ}
    (_hjr : 1 ≤ j) (hjm : j ≤ m) (hjr' : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m)
    (hb : ∀ i k : ℕ, 1 ≤ i → i ≤ k → k ≤ m+1 → b k ≤ b i)
    (hpos : ∀ i : ℕ, 1 ≤ i → i ≤ m+1 → 0 ≤ b i) :
    mixed (deleted b j r) (b j) (deleted b j s) ≤ upper b r s j := by
  unfold upper mixed deleted
  by_cases h1 : j ≤ r
  · rw [if_pos h1, if_pos h1, if_pos (h1.trans hrs)]
    have hx := min_le_left (b (s+1)) (b j)
    split_ifs
    · linarith
    · linarith [hpos (r+1) (by omega) (by omega)]
  by_cases h2 : j ≤ s
  · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
    have hx := min_le_left (b (s+1)) (b j)
    split_ifs
    · linarith
    · linarith [hpos r hjr' (by omega)]
  · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
    have hx := hb s j (hjr'.trans hrs) (le_of_lt (lt_of_not_ge h2)) (by omega)
    rw [if_neg (not_lt.mpr hx), min_eq_right hx, zero_add]

lemma upper_sum {m r s : ℕ} {b : ℕ → ℝ} (hrs : r ≤ s) (hsm : s ≤ m) :
    (∑ i ∈ range m, upper b r s (i+1)) =
      (r:ℝ)*b (r+1)+((s:ℝ)-(r:ℝ))*b r+
      (s:ℝ)*b (s+1)+∑ j ∈ range (m-s), b (s+j+1) := by
  have hm : m = s+(m-s) := by omega
  have hs : s = r+(s-r) := by omega
  have hsplit : (∑ i ∈ range m, upper b r s (i+1)) =
      (∑ i ∈ range s, upper b r s (i+1)) + ∑ i ∈ range (m-s), upper b r s (s+i+1) := by
    calc
      _ = ∑ i ∈ range (s+(m-s)), upper b r s (i+1) :=
        congrArg (fun k => ∑ i ∈ range k, upper b r s (i+1)) hm
      _ = _ := sum_range_add _ _ _
  have hsplit' : (∑ i ∈ range s, upper b r s (i+1)) =
      (∑ i ∈ range r, upper b r s (i+1)) + ∑ i ∈ range (s-r), upper b r s (r+i+1) := by
    calc
      _ = ∑ i ∈ range (r+(s-r)), upper b r s (i+1) :=
        congrArg (fun k => ∑ i ∈ range k, upper b r s (i+1)) hs
      _ = _ := sum_range_add _ _ _
  have h₁ : (∑ i ∈ range r, upper b r s (i+1)) =
      (r:ℝ)*(b (r+1)+b (s+1)) := by
    calc
      _ = ∑ _ ∈ range r, (b (r+1)+b (s+1)) := by
        apply sum_congr rfl
        intro i hi
        exact if_pos (by have ph := mem_range.mp hi; omega)
      _ = _ := by simp [nsmul_eq_mul]
  have h₂ : (∑ i ∈ range (s-r), upper b r s (r+i+1)) =
      ((s:ℝ)-(r:ℝ))*(b r+b (s+1)) := by
    calc
      _ = ∑ _ ∈ range (s-r), (b r+b (s+1)) := by
        apply sum_congr rfl
        intro i hi
        unfold upper
        have hx := mem_range.mp hi
        rw [if_neg (by omega), if_pos (by omega)]
      _ = _ := by simp [nsmul_eq_mul, Nat.cast_sub hrs]
  have h₃ : (∑ i ∈ range (m-s), upper b r s (s+i+1)) =
      ∑ i ∈ range (m-s), b (s+i+1) := by
    apply sum_congr rfl
    intro i hi
    unfold upper
    rw [if_neg (by omega), if_neg (by omega)]
  rw [hsplit, hsplit', h₁, h₂, h₃]
  ring

theorem delete_envelope (B : ℕ) (b : ℕ → ℝ)
    (hz : b (B+2) = 0)
    (hb : ∀ i k : ℕ, 1 ≤ i → i ≤ k → k ≤ B+2 → b k ≤ b i)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ B+2 → 0 ≤ b i) :
    (∑ i ∈ range B, ∑ j ∈ range (B+1),
      mixed (deleted b (j+1) (i+1)) (b (j+1)) (deleted b (j+1) (cut (B+1) (i+1)))) ≤
      envelope (B+1) b := by
  apply le_trans _ (cert_bound_sorted B b hz (fun i hi hi' => hb i (i+1) hi (by omega) (by omega)))
  unfold cert
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  rw [row, ← upper_sum (cut_ge (by omega)) (cut_le _ _)]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  exact mixed_le_upper (by omega) (by omega) (by omega)
    (cut_ge (by omega)) (cut_le _ _) hb hp

#print axioms delete_envelope
end RankTransfer
