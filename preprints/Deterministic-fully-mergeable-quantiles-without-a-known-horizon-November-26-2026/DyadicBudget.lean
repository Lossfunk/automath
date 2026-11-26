import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace DyadicBudget

def band (h : ℕ) : ℕ := (h+1).log2
def pivot (h : ℕ) : ℕ := 2 ^ band h
def denom (h : ℕ) : ℕ := pivot h * (band h + 1) * (band h + 2)

noncomputable def theta (h : ℕ) : ℝ :=
  (band h : ℝ) / (band h + 1) + ((h : ℝ)+1 - (pivot h : ℝ))/(denom h : ℝ)

theorem pivot_pos (h : ℕ) : 0 < pivot h := by unfold pivot; positivity

theorem denom_pos (h : ℕ) : 0 < denom h := by
  unfold denom
  have := pivot_pos h
  positivity

theorem pivot_interval (h : ℕ) : pivot h ≤ h+1 ∧ h+1 < 2*pivot h := by
  constructor
  · exact Nat.log2_self_le (Nat.succ_ne_zero h)
  · have e : h+1 < 2 ^ (band h + 1) := (Nat.log2_lt (Nat.succ_ne_zero h)).mp (show band h < band h+1 from Nat.lt_succ_self _)
    simpa [pivot,pow_succ,Nat.mul_comm] using e

theorem band_mono {h t : ℕ} (le : h ≤ t) : band h ≤ band t :=
  (Nat.le_log2 (Nat.succ_ne_zero t)).mpr ((pivot_interval h).1.trans (by omega))

theorem pivot_mono {h t : ℕ} (le : h ≤ t) : pivot h ≤ pivot t :=
  Nat.pow_le_pow_right (by decide) (band_mono le)

theorem denom_mono {h t : ℕ} (le : h ≤ t) : denom h ≤ denom t := by
  unfold denom
  have h' := band_mono le
  exact Nat.mul_le_mul (Nat.mul_le_mul (pivot_mono le) (by omega)) (by omega)

@[simp] theorem theta_zero : theta 0 = 0 := by
  norm_num [theta,denom,pivot,band,Nat.log2]

theorem theta_le_one (h : ℕ) : theta h ≤ 1 := by
  have hu : (h : ℝ)+1 ≤ 2 * (pivot h : ℝ) := by exact_mod_cast (pivot_interval h).2.le
  have ppos : (0 : ℝ) < pivot h := by exact_mod_cast pivot_pos h
  let p := (pivot h : ℝ)
  let j := (band h : ℝ)
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hp : 0 < p := ppos
  have hu' : (h : ℝ)+1 - p ≤ p := by dsimp [p]; linarith
  unfold theta denom
  push_cast
  change j/(j+1) + ((h : ℝ)+1-p)/(p*(j+1)*(j+2)) ≤ 1
  calc
    _ ≤ j/(j+1) + p/(p*(j+1)*(j+2)) :=
      add_le_add_left (div_le_div_of_nonneg_right hu' (by positivity)) _
    _ = (j+1)/(j+2) := by field_simp; ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)

theorem theta_succ (h : ℕ) : theta (h+1) = theta h + 1/(denom h : ℝ) := by
  have hp := pivot_interval h
  have ppos : (0 : ℝ) < pivot h := by exact_mod_cast pivot_pos h
  by_cases hlt : h+2 < 2*pivot h
  · have hj : band (h+1) = band h := by
      apply le_antisymm _ (band_mono (by omega))
      have hlt' : h+1+1 < 2 ^ (band h+1) := by simpa [pivot,pow_succ,Nat.mul_comm,Nat.add_assoc] using hlt
      have u := (Nat.log2_lt (Nat.succ_ne_zero (h+1))).mpr hlt'
      exact Nat.le_of_lt_succ u
    have hpp : pivot (h+1) = pivot h := by unfold pivot; rw [hj]
    have hd : denom (h+1) = denom h := by unfold denom; rw [hj,hpp]
    unfold theta
    rw [hj,hpp,hd]
    push_cast
    ring
  · have he : h+1+1 = 2*pivot h := by omega
    have he' : h+1+1 = 2^(band h+1) := by simpa [pivot,pow_succ,Nat.mul_comm] using he
    have hj : band (h+1) = band h+1 := by unfold band at ⊢; rw [show h + 1 + 1 = 2 ^ ((h + 1).log2 + 1) from he']; exact Nat.log2_two_pow
    have hpp : pivot (h+1) = h+1+1 := by unfold pivot; rw [hj,← he']
    have heR : (h : ℝ)+1+1 = 2*(pivot h : ℝ) := by exact_mod_cast he
    unfold theta
    conv_lhs => rw [hj,hpp]
    push_cast
    have hr : ((h : ℝ)+1+1) - ((h : ℝ)+1+1) = 0 := sub_self _
    rw [hr,zero_div,add_zero]
    unfold denom
    push_cast
    conv_rhs => rw [add_assoc, div_add_div_same]
    have hin : (h : ℝ)+1-(pivot h : ℝ)+1 = (pivot h : ℝ) := by linarith
    rw [hin]
    have hjp : 0 ≤ (band h : ℝ) := by positivity
    field_simp
    ring

#print axioms theta_succ
#print axioms theta_le_one
end DyadicBudget
