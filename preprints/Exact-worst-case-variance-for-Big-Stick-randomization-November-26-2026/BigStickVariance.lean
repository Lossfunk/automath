import BigStickAllWidths
import CovarianceCut
import Mathlib.Data.Finset.Max

open scoped BigOperators
namespace BigStickVariance
open BigStickAllWidths CovarianceCut

def bit (x : Bool) : ℝ := if x then 1 else 0

def coefficient (shift : ℝ) {n : ℕ} (y₁ y₀ : Fin n → Bool) (i : Fin n) : ℝ :=
  bit (y₁ i) + bit (y₀ i) - shift

noncomputable def risk (b n : ℕ) (shift : ℝ) (y₁ y₀ : Fin n → Bool) : ℝ :=
  pathExp (fun as _ => (weightedTotal (coefficient shift y₁ y₀) as)^2)
    n (centre b) / (n : ℝ)^2

theorem risk_quad (b n : ℕ) (shift : ℝ) (y₁ y₀ : Fin n → Bool) :
    risk b n shift y₁ y₀ =
      qform (covariance b n) (coefficient shift y₁ y₀) / (n : ℝ)^2 := by
  rw [risk, weighted_total_second, qform]

theorem bit_ternary {n : ℕ} (shift : ℝ) (y₁ y₀ : Fin n → Bool) (i : Fin n) :
    coefficient shift y₁ y₀ i = (1 - shift) - 1 ∨
    coefficient shift y₁ y₀ i = 1 - shift ∨
    coefficient shift y₁ y₀ i = (1 - shift) + 1 := by
  unfold coefficient bit
  cases y₁ i <;> cases y₀ i
  · left; simp
  · right; left; simp
  · right; left; simp
  · right; right; simp; ring

theorem binary_round {b n : ℕ} (hb : 0 < b) (shift : ℝ) (y₁ y₀ : Fin n → Bool) :
    ∃ s : Fin n → Bool, risk b n shift y₁ y₀ ≤ risk b n shift s s := by
  classical
  have hd : ∀ i, 0 ≤ covariance b n i i := by
    intro i; rw [covariance_diag_one hb]; norm_num
  obtain ⟨w,hw,hle⟩ := ternary_rounding (covariance b n) hd (1-shift)
    (coefficient shift y₁ y₀) (bit_ternary shift y₁ y₀)
  let s : Fin n → Bool := fun i => decide (w i = (1-shift)+1)
  have hs : coefficient shift s s = w := by
    funext i
    rcases hw i with lo | hi
    · have ne : w i ≠ (1-shift)+1 := by rw [lo]; intro e; linarith
      have si : s i = false := by simp [s, ne]
      simp [coefficient, bit, si, lo]
    · simp [coefficient, bit, s, hi]; ring
  exact ⟨s, by rw [risk_quad, risk_quad, hs]; exact div_le_div_of_nonneg_right hle (sq_nonneg _)⟩

theorem centered_cut (b n : ℕ) (s : Fin n → Bool) :
    risk b n 1 s s =
      (pathExp (fun _ y => (signedPos y)^2) n (centre b) +
        4 * cut (covariance b n) s) / (n : ℝ)^2 := by
  have h : coefficient 1 s s = fun i => endpoint (s i) := by
    funext i; unfold coefficient bit endpoint; cases s i <;> norm_num
  rw [risk_quad, h, centered_endpoint _ _ (covariance_symm b n), terminal_balance_second]
  rfl

theorem raw_cut (b n : ℕ) (s : Fin n → Bool) :
    risk b n 0 s s =
      4 * ((∑ i, if s i then row (covariance b n) i else 0) +
        cut (covariance b n) s) / (n : ℝ)^2 := by
  have h : coefficient 0 s s = fun i => rawEndpoint (s i) := by
    funext i; unfold coefficient bit rawEndpoint; cases s i <;> norm_num
  rw [risk_quad, h, raw_endpoint _ _ (covariance_symm b n)]

theorem centered_optimum {b n : ℕ} (hb : 0 < b) :
    ∃ s : Fin n → Bool,
      (∀ t, cut (covariance b n) t ≤ cut (covariance b n) s) ∧
      (∀ y₁ y₀, risk b n 1 y₁ y₀ ≤
        (pathExp (fun _ y => (signedPos y)^2) n (centre b) +
          4 * cut (covariance b n) s) / (n : ℝ)^2) ∧
      risk b n 1 s s =
        (pathExp (fun _ y => (signedPos y)^2) n (centre b) +
          4 * cut (covariance b n) s) / (n : ℝ)^2 := by
  obtain ⟨s,_,h⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n → Bool)) (cut (covariance b n))
    ⟨fun _ => true, Finset.mem_univ _⟩
  refine ⟨s, fun t => h t (Finset.mem_univ t), ?_, centered_cut b n s⟩
  intro y₁ y₀
  obtain ⟨t,ht⟩ := binary_round hb 1 y₁ y₀
  apply le_trans ht
  rw [centered_cut]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [h t (Finset.mem_univ t)]

noncomputable def augmentedCut (b n : ℕ) (s : Fin n → Bool) : ℝ :=
  (∑ i, if s i then row (covariance b n) i else 0) + cut (covariance b n) s

theorem raw_optimum {b n : ℕ} (hb : 0 < b) :
    ∃ s : Fin n → Bool,
      (∀ t, augmentedCut b n t ≤ augmentedCut b n s) ∧
      (∀ y₁ y₀, risk b n 0 y₁ y₀ ≤ 4 * augmentedCut b n s / (n : ℝ)^2) ∧
      risk b n 0 s s = 4 * augmentedCut b n s / (n : ℝ)^2 := by
  obtain ⟨s,_,h⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n → Bool)) (augmentedCut b n)
    ⟨fun _ => true, Finset.mem_univ _⟩
  refine ⟨s, fun t => h t (Finset.mem_univ t), ?_, raw_cut b n s⟩
  intro y₁ y₀
  obtain ⟨t,ht⟩ := binary_round hb 0 y₁ y₀
  apply le_trans ht
  rw [raw_cut]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hh := h t (Finset.mem_univ t)
  unfold augmentedCut at hh ⊢
  linarith

/-- Unit contribution to the shifted Horvitz–Thompson estimation error.
The usual estimator uses shift 0; subtracting 1/2 from both outcomes uses shift 1. -/
noncomputable def unitHTError (shift a : ℝ) (y₁ y₀ : Bool) : ℝ :=
  2 * (((a + 1) / 2) * (bit y₁ - shift / 2) -
       ((1 - a) / 2) * (bit y₀ - shift / 2)) - (bit y₁ - bit y₀)

theorem unit_ht_identity (shift a : ℝ) (y₁ y₀ : Bool) :
    unitHTError shift a y₁ y₀ = a * (bit y₁ + bit y₀ - shift) := by
  unfold unitHTError
  ring

noncomputable def htError (shift : ℝ) {n : ℕ} (y₁ y₀ : Fin n → Bool) (as : List ℝ) : ℝ :=
  (∑ i, unitHTError shift (allocation as i.val) (y₁ i) (y₀ i)) / (n : ℝ)

theorem ht_error_eq (shift : ℝ) {n : ℕ} (y₁ y₀ : Fin n → Bool) (as : List ℝ) :
    htError shift y₁ y₀ as = weightedTotal (coefficient shift y₁ y₀) as / (n : ℝ) := by
  unfold htError weightedTotal
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [unit_ht_identity, coefficient, mul_comm])

theorem ht_error_mean_zero {b n : ℕ} (hb : 0 < b) (shift : ℝ) (y₁ y₀ : Fin n → Bool) :
    pathExp (fun as _ => htError shift y₁ y₀ as) n (centre b) = 0 := by
  simp only [ht_error_eq, div_eq_mul_inv, mul_comm (weightedTotal _ _)]
  rw [path_scale, weighted_total_mean_zero hb, mul_zero]

theorem ht_error_second (b n : ℕ) (shift : ℝ) (y₁ y₀ : Fin n → Bool) :
    pathExp (fun as _ => (htError shift y₁ y₀ as)^2) n (centre b) = risk b n shift y₁ y₀ := by
  simp only [ht_error_eq, div_pow, div_eq_mul_inv, mul_pow, mul_comm (weightedTotal _ _ ^ 2)]
  rw [path_scale]
  unfold risk
  rw [div_eq_mul_inv, mul_comm, inv_pow]

theorem total_weights (b n : ℕ) (hb : 0 < b) :
    (∑ i, ∑ j, weight (covariance b n) i j) =
      (n : ℝ) - pathExp (fun _ y => (signedPos y)^2) n (centre b) := by
  have h (i j : Fin n) : weight (covariance b n) i j =
      (if i = j then 1 else 0) - covariance b n i j := by
    by_cases he : i = j
    · subst j
      simp [weight, covariance_diag_one hb]
    · simp [weight, he]
  simp only [h, Finset.sum_sub_distrib, terminal_balance_second]
  congr 1
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem centered_bound {b n : ℕ} (hb : 0 < b) (y₁ y₀ : Fin n → Bool) :
    risk b n 1 y₁ y₀ ≤
      (2 * (n : ℝ) - pathExp (fun _ y => (signedPos y)^2) n (centre b)) / (n : ℝ)^2 := by
  obtain ⟨s,hs⟩ := binary_round hb 1 y₁ y₀
  apply le_trans hs
  rw [centered_cut, cut]
  have hc : (∑ i, ∑ j, if s i ≠ s j then weight (covariance b n) i j else 0) ≤
      ∑ i, ∑ j, weight (covariance b n) i j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_rfl
    · by_cases he : i = j
      · simp [weight, he]
      · simpa [weight, he] using covariance_offdiag_nonpos hb i j he
  rw [total_weights b n hb] at hc
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

#print axioms ht_error_mean_zero
#print axioms ht_error_second
#print axioms centered_bound
#print axioms centered_optimum
#print axioms raw_optimum
end BigStickVariance
