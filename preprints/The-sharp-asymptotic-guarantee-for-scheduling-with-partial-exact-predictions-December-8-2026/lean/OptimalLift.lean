import OptimalLayers
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section

open Finset
open scoped BigOperators
namespace RankTransfer.Optimal

def envelope (m : ℕ) (b : ℕ → ℝ) :=
  ∑ i ∈ range m, (k*(2*(i:ℝ))+(2*k-2))*b (i+1)

lemma layer_sum (m i : ℕ) (b : ℕ → ℝ) (hi : 1 ≤ i) :
    (∑ j ∈ range m, (b (j+1)-b (j+2))*layer (j+1) i) =
      if i ≤ m then b i - b (m+1) else 0 := by
  induction m with
  | zero => simp [show ¬ i ≤ 0 by omega]
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold layer
    by_cases h1 : i ≤ m
    · rw [if_pos h1, if_pos (by omega : i ≤ m+1)]
      simp only [Nat.succ_eq_add_one, if_pos (show i ≤ m+1 by omega)]
      ring
    · by_cases h2 : i ≤ m+1
      · have he : i = m+1 := by omega
        simp [h1,h2,he, Nat.succ_eq_add_one, Nat.add_assoc]
      · simp [h1,h2]

lemma envelope_layer (m l : ℕ) (hl : l ≤ m) :
    envelope m (layer l) = k*(l:ℝ)*((l:ℝ)-1)+(2*k-2)*(l:ℝ) := by
  unfold envelope layer
  have he : ((range m).filter (fun i => i+1 ≤ l)) = range l := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, he]
  clear hl he
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

lemma row_sum (m r n : ℕ) (w : ℕ → ℝ) (a : ℕ → ℕ → ℝ) :
    row m r (fun u => ∑ j ∈ range n, w j*a j u) =
      ∑ j ∈ range n, w j*row m r (a j) := by
  dsimp only [row]
  have ht :
      (∑ i ∈ range (m-alt m r), ∑ j ∈ range n, w j*a j (alt m r+i+1)) =
      ∑ j ∈ range n, ∑ i ∈ range (m-alt m r), w j*a j (alt m r+i+1) :=
    sum_comm
  simp only [mul_add, mul_sum, ht, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  ring

lemma cert_sum (B n : ℕ) (w : ℕ → ℝ) (a : ℕ → ℕ → ℝ) :
    cert B (fun u => ∑ j ∈ range n, w j*a j u) =
      ∑ j ∈ range n, w j*cert B (a j) := by
  unfold cert
  simp only [row_sum, mul_sum]
  exact sum_comm

lemma envelope_sum (m n : ℕ) (w : ℕ → ℝ) (a : ℕ → ℕ → ℝ) :
    envelope m (fun u => ∑ j ∈ range n, w j*a j u) =
      ∑ j ∈ range n, w j*envelope m (a j) := by
  unfold envelope
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  ring

lemma row_congr_local {m r : ℕ} {a b : ℕ → ℝ} (hr : 1 ≤ r) (hr' : r ≤ m)
    (hh : ∀ i : ℕ, 1 ≤ i → i ≤ m+1 → a i = b i) : row m r a = row m r b := by
  dsimp only [row]
  have hs := cut_le m r
  have hsr := cut_ge hr'
  rw [hh (r+1) (by omega) (by omega), hh r hr (by omega),
      hh (alt m r+1) (by omega) (by omega)]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  exact hh _ (by omega) (by omega)

theorem cert_bound_sorted (B : ℕ) (b : ℕ → ℝ) (hz : b (B+2) = 0)
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ B+1 → b (i+1) ≤ b i) :
    cert B b ≤ envelope (B+1) b := by
  let w := fun j : ℕ => b (j+1)-b (j+2)
  let a := fun j : ℕ => layer (j+1)
  let d := fun u : ℕ => ∑ j ∈ range (B+1), w j*a j u
  have hd : ∀ i : ℕ, 1 ≤ i → i ≤ B+2 → d i = b i := by
    intro i hi hi'
    dsimp [d,w,a]
    rw [layer_sum (B+1) i b hi]
    by_cases hp : i ≤ B+1
    · simp [hp,hz]
    · have he : i=B+2 := by omega
      simp [hp,he,hz]
  have hc : cert B b = cert B d := by
    unfold cert
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    exact row_congr_local (by omega) (by omega) (fun u h1 h2 => (hd u h1 h2).symm)
  have he : envelope (B+1) b = envelope (B+1) d := by
    unfold envelope
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [hd (i+1) (by omega) (by omega)]
  rw [hc,he,cert_sum,envelope_sum]
  apply sum_le_sum
  intro j hj
  have h := mem_range.mp hj
  have hp : 0 ≤ w j := sub_nonneg.mpr (hb _ (by omega) (by omega))
  apply mul_le_mul_of_nonneg_left _ hp
  rw [show a j = layer (j+1) from rfl, cert_layer _ _ (by omega) (by omega),
    envelope_layer _ _ (by omega)]
  exact opt_prefix_bound (by omega)

#print axioms cert_bound_sorted
end RankTransfer.Optimal
