import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

def bin (v : ℝ) (m k : ℕ) : ℝ :=
  (m.choose k : ℝ) * v^k * (1-v)^(m-k)

theorem bin_nonneg (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1) (m k : ℕ) : 0 ≤ bin v m k := by
  unfold bin
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv _)) (pow_nonneg (sub_nonneg.mpr hv1) _)

theorem bin_total (v : ℝ) (m : ℕ) : (∑ k ∈ Finset.range (m+1), bin v m k)=1 := by
  simpa only [bin,add_sub_cancel,one_pow,mul_comm ((m.choose _ : ℕ) : ℝ),mul_assoc] using
    (add_pow v (1-v) m).symm

theorem bin_shift (v : ℝ) (m k : ℕ) :
    (v*((m:ℝ)+1)/((k:ℝ)+1)) * bin v m k=bin v (m+1) (k+1) := by
  have h : ((m:ℝ)+1)*(m.choose k : ℝ) = ((m+1).choose (k+1) : ℝ)*((k:ℝ)+1) := by
    exact_mod_cast Nat.succ_mul_choose_eq m k
  have e : (m+1)-(k+1)=m-k := by omega
  unfold bin
  rw [e,pow_succ]
  field_simp
  linear_combination (v^(k+1)*(1-v)^(m-k))*h

theorem bin_shift_le_one (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1) (m s : ℕ) :
    (∑ k ∈ Finset.range (m+1), bin v (m+s) (k+s)) ≤ 1 := by
  induction s with
  | zero => simp [bin_total]
  | succ s ih =>
    have ht := bin_total v (m+s+1)
    -- A shift only removes nonnegative coefficients at the left edge of the range.
    have help (f : ℕ → ℝ) (h : ∀ j, 0 ≤ f j) (n l : ℕ) :
        (∑ k ∈ Finset.range n, f (k+l)) ≤ ∑ k ∈ Finset.range (n+l), f k := by
      induction l generalizing f with
      | zero => simp
      | succ l ih =>
        have H := ih (fun k => f (k+1)) (fun _ => h _)
        simp only [Nat.add_succ] at *
        rw [Finset.sum_range_succ']
        apply H.trans
        exact le_add_of_nonneg_right (h _)
    apply (help (bin v (m+s+1)) (bin_nonneg v hv hv1 _) (m+1) (s+1)).trans_eq
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem inverse_one (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1) (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), bin v m k * ((m:ℝ)*v/((k:ℝ)+1))) ≤ 1 := by
  apply le_trans _ (bin_shift_le_one v hv hv1 m 1)
  apply Finset.sum_le_sum
  intro k _
  rw [← bin_shift v m k]
  rw [mul_comm (v*((m:ℝ)+1)/((k:ℝ)+1)) (bin v m k)]
  apply mul_le_mul_of_nonneg_left _ (bin_nonneg v hv hv1 _ _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [hv]

theorem inverse_two (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1) (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), bin v m k * ((m:ℝ)*v/((k:ℝ)+1))^2) ≤ 2 := by
  have h := mul_le_mul_of_nonneg_left (bin_shift_le_one v hv hv1 m 2) (by norm_num : (0:ℝ)≤2)
  rw [mul_one] at h
  apply le_trans _ h
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [show bin v (m+2) (k+2)=bin v ((m+1)+1) ((k+1)+1) by rfl,
    ← bin_shift v (m+1) (k+1), ← bin_shift v m k]
  push_cast
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ bin v m k * ((v*((m:ℝ)+1)/((k:ℝ)+1))^2) := by
      apply mul_le_mul_of_nonneg_left _ (bin_nonneg v hv hv1 _ _)
      apply pow_le_pow_left₀ (by positivity) _ _
      apply div_le_div_of_nonneg_right (by nlinarith only [hv]) (by positivity)
    _ ≤ bin v m k * (2*((v*((m:ℝ)+1)/((k:ℝ)+1))*(v*((m:ℝ)+2)/((k:ℝ)+2)))) := by
      apply mul_le_mul_of_nonneg_left _ (bin_nonneg v hv hv1 _ _)
      rw [pow_two]
      have H : v*((m:ℝ)+1)/((k:ℝ)+1) ≤ 2*(v*((m:ℝ)+2)/((k:ℝ)+2)) := by
        have H₁ : 0 < (k:ℝ)+1 := by positivity
        have H₂ : 0 < (k:ℝ)+2 := by positivity
        apply (div_le_iff₀ H₁).mpr
        rw [show 2*(v*((m:ℝ)+2)/((k:ℝ)+2))*((k:ℝ)+1) =
            (2*v*((m:ℝ)+2)*((k:ℝ)+1))/((k:ℝ)+2) by ring]
        apply (le_div_iff₀ H₂).mpr
        have hp := mul_nonneg hv (show 0 ≤ (m:ℝ)*(k:ℝ)+3*(k:ℝ)+2 by positivity)
        nlinarith only [hp]
      have hh := mul_le_mul_of_nonneg_left H
        (show 0 ≤ v*((m:ℝ)+1)/((k:ℝ)+1) by positivity)
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
    _ = _ := by
      ring

theorem bin_firstMoment (v : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), bin v m k*(k:ℝ)) = (m:ℝ)*v := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,mul_zero,add_zero]
    have ht (k : ℕ) : bin v (m+1) (k+1)*((k+1:ℕ):ℝ) =
        (v*((m:ℝ)+1))*bin v m k := by
      rw [← bin_shift]
      push_cast
      field_simp
    simp_rw [ht,← Finset.mul_sum,bin_total,mul_one,Nat.cast_succ,mul_comm]

def baseBatch (m k : ℕ) := m*(k+1)

theorem bin_base_cost (v : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), bin v m k*(baseBatch m k:ℝ)) = (m:ℝ)+(m:ℝ)^2*v := by
  have h (k : ℕ) : bin v m k*(baseBatch m k:ℝ) =
      (m:ℝ)*(bin v m k*(k:ℝ)+bin v m k) := by
    unfold baseBatch
    push_cast
    ring
  simp only [h,← Finset.mul_sum,Finset.sum_add_distrib,bin_total,bin_firstMoment]
  ring

def inverseScale (v Δ : ℝ) (m k : ℕ) := v/((baseBatch m k:ℝ)*Δ^2)

theorem inverseScale_le (v Δ : ℝ) (hv : 0 ≤ v) (hd : 0 < Δ) (m k : ℕ)
    (hm : 0 < m) (hscale : 1 ≤ (m:ℝ)*Δ) :
    inverseScale v Δ m k ≤ (m:ℝ)*v/((k:ℝ)+1) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hk' : 0 < (k:ℝ)+1 := by positivity
  unfold inverseScale baseBatch
  push_cast
  apply (div_le_div_iff₀ (by positivity) hk').mpr
  have hs : 1 ≤ ((m:ℝ)*Δ)^2 := one_le_pow₀ hscale
  have H := mul_le_mul_of_nonneg_left hs (show 0 ≤ v*((k:ℝ)+1) by positivity)
  convert H using 1 <;> ring

theorem batch_inverse_bounds (v Δ : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1) (hd : 0 < Δ) (m : ℕ)
    (hm : 0 < m) (hscale : 1 ≤ (m:ℝ)*Δ) :
    (∑ k ∈ Finset.range (m+1), bin v m k*inverseScale v Δ m k) ≤ 1 ∧
    (∑ k ∈ Finset.range (m+1), bin v m k*(inverseScale v Δ m k)^2) ≤ 2 := by
  refine ⟨?_,?_⟩
  · apply (Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (m+1)) =>
      mul_le_mul_of_nonneg_left (inverseScale_le v Δ hv hd m k hm hscale) (bin_nonneg v hv hv1 m k))).trans
    exact inverse_one v hv hv1 m
  · apply (Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (m+1)) =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold inverseScale; positivity)
        (inverseScale_le v Δ hv hd m k hm hscale) 2) (bin_nonneg v hv hv1 m k))).trans
    exact inverse_two v hv hv1 m

end PairedDiscordance
#print axioms PairedDiscordance.batch_inverse_bounds
#print axioms PairedDiscordance.bin_base_cost
