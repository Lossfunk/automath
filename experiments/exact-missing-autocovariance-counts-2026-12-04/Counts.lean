import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace GapCounts

def ramp (x : ℤ) : ℤ := max x 0

def overlap (a b c d k : ℤ) : ℤ := max (min b (d-k) - max a (c-k)) 0

theorem overlap_is_four_ramps (a b c d k : ℤ) (hab : a ≤ b) (hcd : c ≤ d) :
    overlap a b c d k =
      ramp (k-(c-b)) - ramp (k-(c-a)) - ramp (k-(d-b)) + ramp (k-(d-a)) := by
  simp only [overlap, ramp, min_def, max_def]
  split_ifs <;> omega

theorem overlap_count (a b c d k : ℤ) :
    ((Finset.Ico a b).filter (fun i => i+k ∈ Finset.Ico c d)).card =
      (overlap a b c d k).toNat := by
  have hx : ((Finset.Ico a b).filter (fun i => i+k ∈ Finset.Ico c d)) =
      Finset.Ico (max a (c-k)) (min b (d-k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff, lt_min_iff]
    omega
  rw [hx, Int.card_Ico]
  simp [overlap, max_def]
  split_ifs <;> omega

def impulse (k e : ℤ) : ℤ := if k=e then 1 else 0

theorem ramp_second (k e : ℤ) :
    ramp (k+1-e) - 2 * ramp (k-e) + ramp (k-1-e) = impulse k e := by
  simp only [ramp, impulse, max_def]
  split_ifs <;> omega

theorem overlap_second (a b c d k : ℤ) (hab : a ≤ b) (hcd : c ≤ d) :
    overlap a b c d (k+1) - 2 * overlap a b c d k + overlap a b c d (k-1) =
    impulse k (c-b) - impulse k (c-a) - impulse k (d-b) + impulse k (d-a) := by
  rw [overlap_is_four_ramps _ _ _ _ _ hab hcd, overlap_is_four_ramps _ _ _ _ _ hab hcd,
      overlap_is_four_ramps _ _ _ _ _ hab hcd]
  have h1 := ramp_second k (c-b)
  have h2 := ramp_second k (c-a)
  have h3 := ramp_second k (d-b)
  have h4 := ramp_second k (d-a)
  omega

/-- Expanding the two mask entries into their disjoint run indicators. -/
theorem expand_masks (U : Finset ℤ) (R : Finset α)
    (bit : α → ℤ → ℤ) (k : ℤ) :
    (∑ i ∈ U, (∑ r ∈ R, bit r i) * (∑ r ∈ R, bit r (i+k))) =
      ∑ a ∈ R, ∑ b ∈ R, ∑ i ∈ U, bit a i * bit b (i+k) := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

def bitIn (a b i : ℤ) : ℤ := if i ∈ Finset.Ico a b then 1 else 0

theorem multiply_indicators (a b c d i k : ℤ) :
    bitIn a b i * bitIn c d (i+k) =
      if i ∈ Finset.Ico a b ∧ i+k ∈ Finset.Ico c d then 1 else 0 := by
  by_cases h1 : i ∈ Finset.Ico a b <;>
    by_cases h2 : i+k ∈ Finset.Ico c d <;> simp [bitIn, h1, h2]

theorem actual_pair_sum (U : Finset ℤ) (a b c d k : ℤ)
    (hU : Finset.Ico a b ⊆ U) :
    (∑ i ∈ U, bitIn a b i * bitIn c d (i+k)) = overlap a b c d k := by
  have hf : U.filter (fun i => i ∈ Finset.Ico a b ∧ i+k ∈ Finset.Ico c d) =
      (Finset.Ico a b).filter (fun i => i+k ∈ Finset.Ico c d) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hU h.1,h⟩⟩
  simp_rw [multiply_indicators]
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one, overlap_count]
  exact Int.toNat_of_nonneg (le_max_right _ _)

theorem actual_mask_sum (U : Finset ℤ) (R : Finset α)
    (a b : α → ℤ) (k : ℤ) (hU : ∀ r ∈ R, Finset.Ico (a r) (b r) ⊆ U) :
    (∑ i ∈ U, (∑ r ∈ R, bitIn (a r) (b r) i) * (∑ r ∈ R, bitIn (a r) (b r) (i+k))) =
      ∑ j ∈ R, ∑ r ∈ R, overlap (a j) (b j) (a r) (b r) k := by
  rw [expand_masks U R (fun r => bitIn (a r) (b r)) k]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro r _
  exact actual_pair_sum U _ _ _ _ _ (hU j hj)

theorem behind_has_no_pairs (a b c d k : ℤ) (h : d ≤ a) (hk : 0 ≤ k) :
    overlap a b c d k = 0 := by
  simp only [overlap, min_def, max_def]
  split_ifs <;> omega

theorem self_overlap (a b k : ℤ) (hk : 0 ≤ k) :
    overlap a b a b k = ramp (b-a-k) := by
  simp only [overlap, ramp, min_def, max_def]
  split_ifs <;> omega

theorem later_pair_zero_before_gap (a b c d k : ℤ) (h : k ≤ c-b) :
    overlap a b c d k = 0 := by
  simp only [overlap, min_def, max_def]
  split_ifs <;> omega

theorem initial_self_slope (a b : ℤ) (hab : a < b) :
    overlap a b a b 1 - overlap a b a b 0 = -1 := by
  rw [self_overlap _ _ _ (by omega), self_overlap _ _ _ (by omega)]
  simp only [ramp,max_def]
  split_ifs <;> omega

theorem sum_second (U : Finset α) (f : α → ℤ → ℤ) (k : ℤ) :
    (∑ x ∈ U, f x (k+1)) - 2 * (∑ x ∈ U, f x k) + (∑ x ∈ U, f x (k-1)) =
      ∑ x ∈ U, (f x (k+1) - 2 * f x k + f x (k-1)) := by
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- With initial count and slope, the impulse sweep recovers every exact count. -/
def sweep (base slope : ℤ) (signal : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (base,slope)
  | n+1 =>
    let p := sweep base slope signal n
    let s := p.2 + signal n
    (p.1 + s, s)

theorem sweep_correct (C : ℕ → ℤ) (s : ℤ) (D : ℕ → ℤ)
    (h0 : C 1 - C 0 = s + D 0)
    (h : ∀ n, C (n+2) - 2*C (n+1) + C n = D (n+1)) :
    ∀ n, (sweep (C 0) s D n).1 = C n ∧
      (sweep (C 0) s D n).2 + D n = C (n+1) - C n := by
  intro n
  induction n with
  | zero => exact ⟨rfl, h0.symm⟩
  | succ n ih =>
    simp only [sweep]
    constructor
    · omega
    · have hh : C (n+1+1) - 2*C (n+1) + C n = D (n+1) := h n
      omega

/-- Padding to n+L suffices for circular correlation at every lag through L. -/
theorem no_alias_at_kept_lag (n N L i j k : ℤ)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i < n) (hj : j < n)
    (hk0 : 0 ≤ k) (hk : k ≤ L) (hN : n+L ≤ N) :
    (j-i) % N = k ↔ j-i = k := by
  by_cases hab : 0 ≤ j-i
  · rw [Int.emod_eq_of_lt hab (by omega)]
  · have hw : (j-i) % N = (j-i+N) % N := by simp
    rw [hw, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

end GapCounts
#print axioms GapCounts.overlap_count
#print axioms GapCounts.overlap_second
#print axioms GapCounts.actual_mask_sum
#print axioms GapCounts.expand_masks
#print axioms GapCounts.behind_has_no_pairs
#print axioms GapCounts.self_overlap
#print axioms GapCounts.sum_second
#print axioms GapCounts.sweep_correct
#print axioms GapCounts.no_alias_at_kept_lag
#print axioms GapCounts.later_pair_zero_before_gap
#print axioms GapCounts.initial_self_slope
