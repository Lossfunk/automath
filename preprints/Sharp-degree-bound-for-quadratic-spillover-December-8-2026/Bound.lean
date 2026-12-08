import Spillover
import Walsh
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators
open Finset
noncomputable section

namespace Spillover

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def c0 (f : Cube V → ℝ) (S : Finset V) : ℝ :=
  if S = ∅ then 0 else coeff f S

theorem variance_eq_full (f : Cube V → ℝ) :
    variance f = ∑ S, (c0 f S)^2 := by
  classical
  rw [variance_eq]
  have he : (∑ S ∈ (univ : Finset (Finset V)).erase ∅, (c0 f S)^2) =
      ∑ S, (c0 f S)^2 := by
    apply sum_subset (erase_subset _ _)
    intro S hi hnot
    have hS : S = ∅ := by by_contra hn; exact hnot (mem_erase.mpr ⟨hn,hi⟩)
    simp [c0, hS]
  rw [← he]
  apply sum_congr rfl
  intro S hs
  simp [c0, (mem_erase.mp hs).1]

theorem variance_read_bound (f : I → Cube V → ℝ) (star : I → Finset V)
    (hf : ∀ i x y, (∀ v ∈ star i, x v = y v) → f i x = f i y)
    (k : ℕ) (hread : ∀ v, ((univ : Finset I).filter fun i => v ∈ star i).card ≤ k) :
    variance (fun x => ∑ i, f i x) ≤ (k : ℝ) * ∑ i, variance (f i) := by
  classical
  let readers (S : Finset V) : Finset I :=
    if S = ∅ then ∅ else univ.filter fun i => S ⊆ star i
  have hr : ∀ S, (readers S).card ≤ k := by
    intro S
    by_cases h : S = ∅
    · simp [readers, h]
    · simp only [readers, if_neg h]
      exact readers_of_nonempty_support star S (nonempty_iff_ne_empty.mpr h) k hread
  have hz : ∀ S i, i ∉ readers S → c0 (f i) S = 0 := by
    intro S i hi
    by_cases h : S = ∅
    · simp [c0,h]
    · simp only [c0, if_neg h]
      apply coeff_vanish (f i) (star i) S (hf i)
      simpa [readers,h] using hi
  have hc : ∀ S, c0 (fun x => ∑ i, f i x) S = ∑ i, c0 (f i) S := by
    intro S
    by_cases h : S = ∅
    · simp [c0,h]
    · simp [c0,h,coeff_sum]
  rw [variance_eq_full]
  simp_rw [hc, variance_eq_full (f _)]
  exact coefficient_read_bound (fun i S => c0 (f i) S) readers hz k hr

theorem average_mono (f g : Cube V → ℝ) (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x)
    (Nat.cast_nonneg _)

theorem avg_scale (c : ℝ) (f : Cube V → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

theorem variance_scale (c : ℝ) (f : Cube V → ℝ) :
    variance (fun x => c * f x) = c^2 * variance f := by
  unfold variance
  rw [avg_scale]
  simp_rw [mul_pow]
  rw [avg_scale]
  ring

def pairWeight (N : Finset V) (x : Cube V) : ℝ :=
  (4 * (N.card : ℝ) / ((N.card : ℝ)-1)) * ∑ A ∈ N.powersetCard 2, chi A x

theorem pairWeight_rep (N : Finset V) (x : Cube V) :
    pairWeight N x = ∑ A : Finset V,
      (if A ∈ N.powersetCard 2 then (4 * (N.card : ℝ) / ((N.card : ℝ)-1))
       else 0) * chi A x := by
  classical
  unfold pairWeight
  rw [mul_sum]
  calc
    _ = ∑ A ∈ N.powersetCard 2,
      (if A ∈ N.powersetCard 2 then (4 * (N.card : ℝ) / ((N.card : ℝ)-1))
       else 0) * chi A x := by
      apply sum_congr rfl
      intro A ha
      simp [ha]
    _ = _ := sum_subset (subset_univ _) (fun A _ ha => by simp [ha])

theorem coeff_rep {f : Cube V → ℝ} (c : Finset V → ℝ)
    (hf : ∀ x, f x = ∑ A, c A * chi A x) (S : Finset V) :
    coeff f S = c S := by
  classical
  unfold coeff
  simp_rw [hf, sum_mul]
  have hs : avg (fun x => ∑ i, c i * chi i x * chi S x) =
        ∑ i, c i * avg (fun x => chi i x * chi S x) := by
    unfold avg
    simp_rw [mul_assoc]
    rw [sum_comm]
    rw [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum, div_eq_mul_inv, mul_assoc]
  rw [hs]
  simp_rw [chi_orthogonal, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single S]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem cast_choose_two (d : ℕ) : ((d.choose 2 : ℕ) : ℝ) = (d:ℝ)*((d:ℝ)-1)/2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring

theorem moment_pairWeight (N : Finset V) (hdeg : 2 ≤ N.card) :
    avg (fun x => pairWeight N x ^ 2) = 8 * (N.card : ℝ)^3 / ((N.card : ℝ)-1) := by
  classical
  simp only [pow_two]
  rw [avg_mul_eq]
  simp_rw [coeff_rep _ (pairWeight_rep N)]
  simp_rw [← pow_two, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [← sum_filter]
  have hh : (univ : Finset (Finset V)).filter (fun a => a ∈ N.powersetCard 2) =
      N.powersetCard 2 := by ext a; simp
  rw [hh, sum_const, nsmul_eq_mul, card_powersetCard, cast_choose_two, mul_comm]
  exact (pair_weight_second_moment _ (by exact_mod_cast hdeg)).1

theorem bounded_pairVariance (N : Finset V) (hdeg : 2 ≤ N.card)
    (Y : Cube V → ℝ) (hy : ∀ x, |Y x| ≤ 1) :
    variance (fun x => (Y x)^2 * pairWeight N x) ≤ 16 * (N.card : ℝ)^2 := by
  unfold variance
  refine le_trans (sub_le_self _ (sq_nonneg _)) ?_
  refine le_trans (average_mono _ (fun x => pairWeight N x ^ 2) ?_) ?_
  · intro x
    rw [mul_pow]
    have hh : (Y x)^2 ≤ 1 := by
      have habs := abs_le.mp (hy x)
      nlinarith [mul_nonneg (show 0 ≤ 1 - Y x by linarith) (show 0 ≤ 1 + Y x by linarith)]
    have hs : ((Y x)^2)^2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg (Y x))]
    simpa using mul_le_mul_of_nonneg_right hs (sq_nonneg (pairWeight N x))
  · rw [moment_pairWeight N hdeg]
    exact (pair_weight_second_moment _ (by exact_mod_cast hdeg)).2

#print axioms Spillover.variance_read_bound
#print axioms Spillover.bounded_pairVariance
end Spillover
