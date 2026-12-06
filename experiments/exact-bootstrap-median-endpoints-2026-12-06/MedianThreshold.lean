import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic

open scoped BigOperators

/-- For sorted middle ranks, only the straddling case depends on both ranks. -/
theorem middle_pair_cutoff (a b t : ℤ) (h : a ≤ b) :
    a + b ≤ t ↔ 2*b ≤ t ∨ (2*a ≤ t ∧ t < 2*b ∧ b ≤ t-a) := by omega

/-- Every borderline lower endpoint asks for a single interval of upper endpoints. -/
theorem upper_window (a b t : ℤ) :
    (t < 2*b ∧ a+b ≤ t) ↔ (t < 2*b ∧ b ≤ t-a) := by omega

/-- Group masses of upper endpoints by a cumulative suffix difference. -/
theorem power_differences_telescope (p : ℕ → ℤ) (q l : ℕ) :
    (∑ j ∈ Finset.range l, (p (q+j) - p (q+j+1))) = p q - p (q+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    rw [← Nat.add_assoc]
    omega

theorem grouped_pair_mass (B L : ℤ) (p : ℕ → ℤ) (q l : ℕ) :
    (∑ j ∈ Finset.range l, B*L*(p (q+j) - p (q+j+1))) =
      B*L*(p q - p (q+l)) := by
  rw [← Finset.mul_sum, power_differences_telescope]

/-- The reflected endpoint uses a strict comparison at its lower quantile. -/
theorem upper_endpoint_complement (cdf before total : ℤ)
    (hl : cdf = total-before) :
    40*cdf > total ↔ 40*before < 39*total := by omega

/-- Two exact adjacent-grid checks suffice, regardless of how x was proposed. -/
theorem certify_first_grid_crossing (f : ℤ → ℤ) (mono : Monotone f)
    (x p : ℤ) (lo : f (x-1) < p) (hi : p ≤ f x) :
    p ≤ f x ∧ ∀ y : ℤ, y < x → f y < p := by
  refine ⟨hi, ?_⟩
  intro y hy
  have h : y ≤ x-1 := by omega
  exact lt_of_le_of_lt (mono h) lo

#print axioms certify_first_grid_crossing
#print axioms middle_pair_cutoff
#print axioms upper_window
#print axioms power_differences_telescope
#print axioms grouped_pair_mass
#print axioms upper_endpoint_complement
