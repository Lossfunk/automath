import Mathlib.Combinatorics.Derangements.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter
open scoped Topology

namespace DerangementPeriod

private noncomputable def ratio (n : ℕ) : ℝ := (numDerangements n : ℝ) / n.factorial

private theorem ratio_succ (n : ℕ) :
    ratio (n + 1) = ratio n + (-1 : ℝ) ^ (n + 1) / (n + 1).factorial := by
  have h := congrArg (fun k : ℤ => (k : ℝ)) (numDerangements_succ n)
  push_cast at h
  unfold ratio
  rw [h, Nat.factorial_succ]
  push_cast
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [pow_succ]
  field_simp [hn.ne', hf.ne']
  ring

private theorem ratio_step_two (n : ℕ) :
    ratio (n + 2) = ratio n +
      ((-1 : ℝ) ^ (n + 1)) * ((1 : ℝ) / ↑((n + 1).factorial) -
        (1 : ℝ) / ↑((n + 2).factorial)) := by
  rw [show n + 2 = (n + 1) + 1 by omega, ratio_succ (n + 1), ratio_succ n]
  rw [show (-1 : ℝ) ^ (n + 1 + 1) = -((-1 : ℝ) ^ (n + 1)) by rw [pow_succ]; ring]
  ring

private theorem factorial_inv_pos_diff (n : ℕ) :
    (0 : ℝ) < 1 / ↑((n + 1).factorial) - 1 / ↑((n + 2).factorial) := by
  apply sub_pos.mpr
  apply one_div_lt_one_div_of_lt (by positivity)
  have h : (n + 1).factorial < (n + 2).factorial := by
    rw [show n+2 = (n+1)+1 by omega, Nat.factorial_succ]
    have hpos := Nat.factorial_pos (n+1)
    have hr := Nat.mul_lt_mul_of_pos_right (show 1 < n+1+1 by omega) hpos
    simpa using hr
  exact_mod_cast h

private theorem ratio_even_strict : StrictAnti (fun k : ℕ => ratio (2*k)) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  change ratio (2*(k+1)) < ratio (2*k)
  rw [show 2*(k+1) = 2*k+2 by ring, ratio_step_two]
  have h : Odd (2*k+1) := ⟨k, by ring⟩
  rw [h.neg_one_pow]
  linarith [factorial_inv_pos_diff (2*k)]

private theorem ratio_odd_strict : StrictMono (fun k : ℕ => ratio (2*k+1)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  change ratio (2*k+1) < ratio (2*(k+1)+1)
  rw [show 2*(k+1)+1 = (2*k+1)+2 by ring, ratio_step_two]
  have h : Even (2*k+1+1) := ⟨k+1, by ring⟩
  rw [h.neg_one_pow]
  linarith [factorial_inv_pos_diff (2*k+1)]

private theorem ratio_bracket (k : ℕ) :
    ratio (2*k+1) < Real.exp (-1) ∧ Real.exp (-1) < ratio (2*k) := by
  have he := numDerangements_tendsto_inv_e.comp
    (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)
  have ho := numDerangements_tendsto_inv_e.comp
    (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n+1 by omega) tendsto_id)
  constructor
  · exact (ratio_odd_strict (Nat.lt_succ_self k)).trans_le
      (ratio_odd_strict.monotone.ge_of_tendsto ho (k+1))
  · exact (ratio_even_strict.antitone.le_of_tendsto he (k+1)).trans_lt
      (ratio_even_strict (Nat.lt_succ_self k))

/-- The signs and strict unit bounds on the scaled error for consecutive truncations. -/
private theorem sharp_error_bounds (n : ℕ) :
    let e : ℝ := (n.factorial : ℝ) * Real.exp (-1) - numDerangements n
    if Even n then -(1/((n:ℝ)+1)) < e ∧ e < 0 else 0 < e ∧ e < 1/((n:ℝ)+1) := by
  have hf : (0:ℝ) < (n.factorial : ℝ) := by positivity
  have hstep := ratio_succ n
  have hfactor : ((n + 1).factorial : ℝ) = ((n:ℝ)+1) * n.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  let e : ℝ := (n.factorial : ℝ) * Real.exp (-1) - numDerangements n
  change if Even n then -(1/((n:ℝ)+1)) < e ∧ e < 0 else 0 < e ∧ e < 1/((n:ℝ)+1)
  have err : e = (n.factorial : ℝ) * (Real.exp (-1) - ratio n) := by
    dsimp [e, ratio]
    field_simp [hf.ne']
    ring
  rw [err]
  split_ifs with h
  · rcases h with ⟨k,hk⟩
    have hnE : n = 2*k := by omega
    have hnO : Odd (n+1) := ⟨k, by omega⟩
    have hlo : ratio (n+1) < Real.exp (-1) := by
      rw [hnE]
      exact (ratio_bracket k).1
    have hhi : Real.exp (-1) < ratio n := hnE ▸ (ratio_bracket k).2
    rw [hnO.neg_one_pow, hfactor, neg_div] at hstep
    constructor
    · have h : -(1 / ((↑n + 1) * ↑(n.factorial))) < Real.exp (-1) - ratio n := by
        linarith
      have hm := mul_lt_mul_of_pos_left h hf
      have hid : (n.factorial : ℝ) * -(1 / ((↑n + 1) * ↑(n.factorial))) =
          -(1 / ((n:ℝ) + 1)) := by field_simp [hf.ne', hn.ne']; ring
      rw [hid] at hm
      exact hm
    · exact mul_neg_of_pos_of_neg hf (sub_neg.mpr hhi)
  · rcases Nat.not_even_iff_odd.mp h with ⟨k,hk⟩
    have hEven : Even (n+1) := ⟨k+1, by omega⟩
    have hlo : ratio n < Real.exp (-1) := hk ▸ (ratio_bracket k).1
    have hhi : Real.exp (-1) < ratio (n+1) := by
      rw [show n+1 = 2*(k+1) by omega]
      exact (ratio_bracket (k+1)).2
    rw [hEven.neg_one_pow, hfactor] at hstep
    constructor
    · exact mul_pos hf (sub_pos.mpr hlo)
    · have h : Real.exp (-1) - ratio n < 1 / ((↑n + 1) * ↑(n.factorial)) := by
        linarith
      have hm := mul_lt_mul_of_pos_left h hf
      have hid : (n.factorial : ℝ) * (1 / ((↑n + 1) * ↑(n.factorial))) =
          1 / ((n:ℝ) + 1) := by field_simp [hf.ne', hn.ne']; ring
      rw [hid] at hm
      exact hm


private theorem exp_error_bounds (n : ℕ) :
    let e : ℝ := (n.factorial : ℝ) * Real.exp (-1) - numDerangements n
    if Even n then -1 < e ∧ e < 0 else 0 < e ∧ e < 1 := by
  have hf : (0:ℝ) < (n.factorial : ℝ) := by positivity
  have hstep := ratio_succ n
  have hfactor : ((n + 1).factorial : ℝ) = ((n:ℝ)+1) * n.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  let e : ℝ := (n.factorial : ℝ) * Real.exp (-1) - numDerangements n
  change if Even n then -1 < e ∧ e < 0 else 0 < e ∧ e < 1
  have err : e = (n.factorial : ℝ) * (Real.exp (-1) - ratio n) := by
    dsimp [e, ratio]
    field_simp [hf.ne']
    ring
  rw [err]
  split_ifs with h
  · rcases h with ⟨k,hk⟩
    have hnE : n = 2*k := by omega
    have hnO : Odd (n+1) := ⟨k, by omega⟩
    have hlo : ratio (n+1) < Real.exp (-1) := by
      rw [hnE]
      exact (ratio_bracket k).1
    have hhi : Real.exp (-1) < ratio n := hnE ▸ (ratio_bracket k).2
    rw [hnO.neg_one_pow, hfactor, neg_div] at hstep
    constructor
    · have h : -(1 / ((↑n + 1) * ↑(n.factorial))) < Real.exp (-1) - ratio n := by
        linarith
      have hm := mul_lt_mul_of_pos_left h hf
      have hid : (n.factorial : ℝ) * -(1 / ((↑n + 1) * ↑(n.factorial))) =
          -(1 / ((n:ℝ) + 1)) := by field_simp [hf.ne', hn.ne']; ring
      rw [hid] at hm
      have hle : (1:ℝ) / ((n:ℝ)+1) ≤ 1 := (div_le_iff₀ hn).2 (by linarith)
      linarith
    · exact mul_neg_of_pos_of_neg hf (sub_neg.mpr hhi)
  · rcases Nat.not_even_iff_odd.mp h with ⟨k,hk⟩
    have hEven : Even (n+1) := ⟨k+1, by omega⟩
    have hlo : ratio n < Real.exp (-1) := hk ▸ (ratio_bracket k).1
    have hhi : Real.exp (-1) < ratio (n+1) := by
      rw [show n+1 = 2*(k+1) by omega]
      exact (ratio_bracket (k+1)).2
    rw [hEven.neg_one_pow, hfactor] at hstep
    constructor
    · exact mul_pos hf (sub_pos.mpr hlo)
    · have h : Real.exp (-1) - ratio n < 1 / ((↑n + 1) * ↑(n.factorial)) := by
        linarith
      have hm := mul_lt_mul_of_pos_left h hf
      have hid : (n.factorial : ℝ) * (1 / ((↑n + 1) * ↑(n.factorial))) =
          1 / ((n:ℝ) + 1) := by field_simp [hf.ne', hn.ne']; ring
      rw [hid] at hm
      have hle : (1:ℝ) / ((n:ℝ)+1) ≤ 1 := (div_le_iff₀ hn).2 (by linarith)
      exact hm.trans_le hle


/-- Multiplying the sequence by the positive denominator gives an integer sequence. -/
noncomputable def scaledResidual (m n : ℕ) : ℤ :=
  (m : ℤ) * ⌊(n.factorial : ℝ) * Real.exp (-1) / m⌋ - (numDerangements n : ℤ)

private theorem scaledResidual_bounds (m n : ℕ) (hm : 0 < m) :
    if Even n then -(m:ℤ) ≤ scaledResidual m n ∧ scaledResidual m n ≤ -1
    else 1-(m:ℤ) ≤ scaledResidual m n ∧ scaledResidual m n ≤ 0 := by
  let X : ℝ := n.factorial * Real.exp (-1)
  let E : ℝ := X - (numDerangements n : ℝ)
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hlo : ((scaledResidual m n : ℤ) : ℝ) ≤ E := by
    have h := Int.floor_le (X / m)
    have hl := (le_div_iff₀ hmR).1 h
    dsimp [scaledResidual, E, X] at *
    push_cast
    linarith
  have hhi : E < ((scaledResidual m n : ℤ) : ℝ) + m := by
    have h := Int.lt_floor_add_one (X / m)
    have hh := (div_lt_iff₀ hmR).1 h
    dsimp [scaledResidual, E, X] at *
    push_cast
    linarith [hh]
  have h := exp_error_bounds n
  change (if Even n then -1 < E ∧ E < 0 else 0 < E ∧ E < 1) at h
  split_ifs at h ⊢ with he
  · have ha : ((scaledResidual m n : ℤ) : ℝ) < 0 := lt_of_le_of_lt hlo h.2
    have hb : (-1:ℝ) < ((scaledResidual m n : ℤ) : ℝ) + m := lt_trans h.1 hhi
    have haZ : scaledResidual m n < 0 := by exact_mod_cast ha
    have hbZ : (-1:ℤ) < scaledResidual m n + (m:ℤ) := by exact_mod_cast hb
    omega
  · have ha : ((scaledResidual m n : ℤ) : ℝ) < 1 := lt_of_le_of_lt hlo h.2
    have hb : (0:ℝ) < ((scaledResidual m n : ℤ) : ℝ) + m := lt_trans h.1 hhi
    have haZ : scaledResidual m n < 1 := by exact_mod_cast ha
    have hbZ : (0:ℤ) < scaledResidual m n + (m:ℤ) := by exact_mod_cast hb
    omega

private def d (m n : ℕ) : ZMod m := numDerangements n

private theorem d_succ (m n : ℕ) :
    d m (n+1) = ((n:ZMod m)+1) * d m n + (-1 : ZMod m) ^ (n+1) := by
  have h := congrArg (fun k : ℤ => (k : ZMod m)) (numDerangements_succ n)
  push_cast at h
  unfold d
  rw [h, pow_succ]
  ring

private theorem d_zero (m : ℕ) : d m 0 = 1 := by simp [d]
private theorem d_one (m : ℕ) : d m 1 = 0 := by simp [d]
private theorem d_two (m : ℕ) : d m 2 = 1 := by rw [show 2 = 1+1 by decide, d_succ, d_one]; norm_num

private theorem scaledResidual_cast (m n : ℕ) :
    (scaledResidual m n : ZMod m) = -d m n := by
  simp [scaledResidual, d]

private theorem d_periodic (m T : ℕ) (hEven : Even T) (hDvd : m ∣ T) :
    ∀ n : ℕ, d m (n+T) = d m n := by
  have hCast := (ZMod.natCast_zmod_eq_zero_iff_dvd T m).2 hDvd
  have hPow : (-1 : ZMod m)^T = 1 := hEven.neg_one_pow
  intro n
  induction n with
  | zero =>
    simp only [Nat.zero_add]
    rw [d_zero]
    cases T with
    | zero => exact d_zero m
    | succ t =>
      rw [d_succ]
      have hh : (t : ZMod m)+1 = 0 := by simpa using hCast
      rw [hh, zero_mul, zero_add, hPow]
  | succ n ih =>
    rw [show n+1+T = n+T+1 by omega, d_succ, d_succ, ih]
    push_cast
    rw [hCast, add_zero, show n+T+1 = (n+1)+T by omega, pow_add, hPow, mul_one]

private theorem period_dvd_of_d (m T : ℕ)
    (hD : ∀ n : ℕ, d m (n+T) = d m n) : m ∣ T := by
  have hs0 : d m T = 1 := by simpa [d_zero] using hD 0
  have hs1 : d m (T+1) = 0 := by simpa [Nat.add_comm 1 T, d_one] using hD 1
  have hs2 : d m (T+2) = 1 := by simpa [Nat.add_comm 2 T, d_two] using hD 2
  have hp := d_succ m (T+1)
  rw [hs1, mul_zero, zero_add, show T+1+1 = T+2 by omega, hs2] at hp
  have hp' : (-1 : ZMod m)^T = 1 := by
    rw [pow_add] at hp
    norm_num at hp
    exact hp.symm
  have hh := d_succ m T
  rw [hs1, hs0, mul_one, pow_succ, hp', one_mul] at hh
  have hv : (T : ZMod m) = 0 := by
    calc
      (T : ZMod m) = ((T : ZMod m) + 1) + -1 := by ring
      _ = 0 := hh.symm
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd T m).1 hv

private theorem period_dvd (m T : ℕ)
    (h : ∀ n : ℕ, scaledResidual m (n+T) = scaledResidual m n) : m ∣ T := by
  have hD (n : ℕ) : d m (n+T) = d m n := by
    have h' := congrArg (fun z : ℤ => (z : ZMod m)) (h n)
    change (scaledResidual m (n+T) : ZMod m) = (scaledResidual m n : ZMod m) at h'
    rw [scaledResidual_cast, scaledResidual_cast, neg_inj] at h'
    exact h'
  exact period_dvd_of_d m T hD

private theorem dvd_two_of_odd_period_d (m T : ℕ) (hO : Odd T)
    (hD : ∀ n : ℕ, d m (n+T) = d m n) : m ∣ 2 := by
  have hs1 : d m (T+1) = 0 := by simpa [Nat.add_comm 1 T, d_one] using hD 1
  have hs2 : d m (T+2) = 1 := by simpa [Nat.add_comm 2 T, d_two] using hD 2
  have hp := d_succ m (T+1)
  rw [hs1, mul_zero, zero_add, show T+1+1 = T+2 by omega, hs2] at hp
  rw [pow_add, hO.neg_one_pow] at hp
  norm_num at hp
  have hv : (2 : ZMod m) = 0 := by
    calc
      (2 : ZMod m) = 1 + 1 := by norm_num
      _ = -1 + 1 := congrArg (fun z : ZMod m => z + 1) hp
      _ = 0 := neg_add_cancel 1
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd 2 m).1 (by simpa using hv)
private theorem period_even (m T : ℕ) (hm : 0 < m)
    (h : ∀ n : ℕ, scaledResidual m (n+T) = scaledResidual m n) : Even T := by
  by_contra hne
  have hO := Nat.not_even_iff_odd.mp hne
  have hD (n : ℕ) : d m (n+T) = d m n := by
    have h' := congrArg (fun z : ℤ => (z : ZMod m)) (h n)
    change (scaledResidual m (n+T) : ZMod m) = (scaledResidual m n : ZMod m) at h'
    rw [scaledResidual_cast, scaledResidual_cast, neg_inj] at h'
    exact h'
  have hd := dvd_two_of_odd_period_d m T hO hD
  have hm2 : m ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hm_cases : m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl
  · have hl := scaledResidual_bounds 1 T (by decide)
    have h0 := scaledResidual_bounds 1 0 (by decide)
    rw [if_neg hne] at hl
    simp only [Nat.cast_one, sub_self] at hl
    have h' := h 0
    simp only [Nat.zero_add] at h'
    have hEven0 : Even (0 : ℕ) := ⟨0, rfl⟩
    rw [if_pos hEven0] at h0
    omega
  · have hE := Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd (period_dvd 2 T h))
    exact hne hE

private theorem scaledResidual_eq_of_d (m a b : ℕ) (hm : 0 < m)
    (he : Even a ↔ Even b) (hd : d m a = d m b) : scaledResidual m a = scaledResidual m b := by
  let v : ℤ := if Even b then (m : ℤ) else (m : ℤ)-1
  have hmem (n : ℕ) (hn : Even n ↔ Even b) :
      0 ≤ scaledResidual m n + v ∧ scaledResidual m n + v < (m : ℤ) := by
    have hb := scaledResidual_bounds m n hm
    by_cases h : Even b
    · simp only [v, if_pos h, if_pos (hn.mpr h)] at *
      omega
    · simp only [v, if_neg h, if_neg (fun hn' => h (hn.mp hn'))] at *
      omega
  have hma := hmem a he
  have hmb := hmem b Iff.rfl
  have hz : ((scaledResidual m a + v : ℤ) : ZMod m) = (scaledResidual m b + v : ℤ) := by
    push_cast
    rw [scaledResidual_cast, scaledResidual_cast, hd]
  have heq := (ZMod.intCast_eq_intCast_iff _ _ _).1 hz
  change (scaledResidual m a + v) % (m : ℤ) = (scaledResidual m b + v) % (m : ℤ) at heq
  rw [Int.emod_eq_of_lt hma.1 hma.2, Int.emod_eq_of_lt hmb.1 hmb.2] at heq
  omega

/-- A natural number is a period of the scaled sequence iff it is a common
multiple of the denominator and 2. This includes the trivial period zero. -/
theorem scaledResidual_period_iff (m T : ℕ) (hm : 0 < m) :
    (∀ n : ℕ, scaledResidual m (n+T) = scaledResidual m n) ↔ Even T ∧ m ∣ T := by
  constructor
  · intro h
    exact ⟨period_even m T hm h, period_dvd m T h⟩
  · rintro ⟨he, hd⟩ n
    apply scaledResidual_eq_of_d m (n+T) n hm
    · rw [Nat.even_iff, Nat.even_iff, Nat.add_mod, Nat.even_iff.mp he, Nat.add_zero, Nat.mod_mod]
    · exact d_periodic m T he hd n

/-- Reshetnikov's unscaled sequence for the reciprocal of a positive denominator. -/
noncomputable def residual (m n : ℕ) : ℝ :=
  (⌊(n.factorial : ℝ) * Real.exp (-1) / m⌋ : ℤ) - (numDerangements n : ℝ) / m

private theorem residual_scale (m n : ℕ) (hm : 0 < m) :
    (m : ℝ) * residual m n = (scaledResidual m n : ℝ) := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold residual scaledResidual
  push_cast
  field_simp [hmR]
  ring

/-- Exact period classification for the original MathOverflow sequence at q=1/m. -/
theorem residual_period_iff (m T : ℕ) (hm : 0 < m) :
    (∀ n : ℕ, residual m (n+T) = residual m n) ↔ Even T ∧ m ∣ T := by
  rw [← scaledResidual_period_iff m T hm]
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · intro h n
    have hh := h n
    have he := congrArg (fun x : ℝ => (m:ℝ)*x) hh
    change (m:ℝ)*residual m (n+T) = (m:ℝ)*residual m n at he
    rw [residual_scale m _ hm, residual_scale m _ hm] at he
    exact_mod_cast he
  · intro h n
    apply mul_left_cancel₀ hmR
    rw [residual_scale m _ hm, residual_scale m _ hm, h n]

/-- The conjectured least positive period, in its even/odd form. -/
theorem residual_least_positive_period (m : ℕ) (hm : 0 < m) :
    let L := if Even m then m else 2*m
    0 < L ∧ (∀ n : ℕ, residual m (n+L) = residual m n) ∧
      (∀ T : ℕ, 0 < T → (∀ n : ℕ, residual m (n+T) = residual m n) → L ≤ T) := by
  dsimp
  split_ifs with he
  · refine ⟨hm, (residual_period_iff m m hm).2 ⟨he, dvd_rfl⟩, ?_⟩
    intro T hT hP
    exact Nat.le_of_dvd hT ((residual_period_iff m T hm).1 hP).2
  · refine ⟨by omega, (residual_period_iff m (2*m) hm).2 ⟨⟨m, by ring⟩, dvd_mul_left m 2⟩, ?_⟩
    intro T hT hP
    obtain ⟨hEven, hDvd⟩ := (residual_period_iff m T hm).1 hP
    obtain ⟨k, rfl⟩ := hDvd
    have hk : 0 < k := by
      cases k with
      | zero => simp at hT
      | succ k => omega
    have hke : Even k := (Nat.even_mul.mp hEven).resolve_left he
    have hk2 : 2 ≤ k := by
      rw [Nat.even_iff] at hke
      omega
    calc
      2*m = m*2 := Nat.mul_comm _ _
      _ ≤ m*k := Nat.mul_le_mul_left m hk2

#print axioms residual_period_iff
#print axioms residual_least_positive_period


/-- Integer multiple of Reshetnikov's sequence for q = a/m. -/
noncomputable def rationalResidual (a : ℤ) (m n : ℕ) : ℤ :=
  (m : ℤ) * ⌊(a : ℝ) * ((n.factorial : ℝ) * Real.exp (-1)) / m⌋ -
    a * (numDerangements n : ℤ)

private theorem rationalResidual_cast (a : ℤ) (m n : ℕ) :
    (rationalResidual a m n : ZMod m) = -(a : ZMod m) * d m n := by
  simp [rationalResidual, d]

private theorem rationalResidual_bounds (a : ℤ) (m n : ℕ) (hm : 0 < m)
    (ha : a ≠ 0) (hn : a.natAbs ≤ n+1) :
    if (Even n ↔ 0 < a) then -(m:ℤ) ≤ rationalResidual a m n ∧ rationalResidual a m n ≤ -1
    else 1-(m:ℤ) ≤ rationalResidual a m n ∧ rationalResidual a m n ≤ 0 := by
  let X : ℝ := n.factorial * Real.exp (-1)
  let E : ℝ := X - (numDerangements n : ℝ)
  let G : ℝ := (a:ℝ) * E
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hlo : ((rationalResidual a m n : ℤ) : ℝ) ≤ G := by
    have h := Int.floor_le ((a:ℝ)*X / m)
    have hl := (le_div_iff₀ hmR).1 h
    dsimp [rationalResidual, G, E, X] at *
    push_cast
    linarith [mul_sub (a:ℝ) ((n.factorial:ℝ)*Real.exp (-1)) (numDerangements n:ℝ)]
  have hhi : G < ((rationalResidual a m n : ℤ) : ℝ) + m := by
    have h := Int.lt_floor_add_one ((a:ℝ)*X / m)
    have hh := (div_lt_iff₀ hmR).1 h
    dsimp [rationalResidual, G, E, X] at *
    push_cast
    linarith [mul_sub (a:ℝ) ((n.factorial:ℝ)*Real.exp (-1)) (numDerangements n:ℝ),
      add_mul ((⌊(a:ℝ) * (↑n.factorial * Real.exp (-1)) / ↑m⌋ : ℤ):ℝ) 1 (m:ℝ)]
  have h := sharp_error_bounds n
  change (if Even n then -(1/((n:ℝ)+1)) < E ∧ E < 0
    else 0 < E ∧ E < 1/((n:ℝ)+1)) at h
  have hf : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hab : |(a:ℝ)| ≤ (n:ℝ)+1 := by
    have hh : (a.natAbs:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hn
    have habZ : |a| ≤ (↑(n+1):ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hn
    exact_mod_cast habZ
  have hr : |(a:ℝ)| / ((n:ℝ)+1) ≤ 1 := (div_le_iff₀ hf).2 (by simpa using hab)
  have hapos : (0:ℝ) < |(a:ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have herr_abs : |E| < 1/((n:ℝ)+1) := by
    split_ifs at h with he
    · rw [abs_of_neg h.2]; linarith [h.1]
    · rw [abs_of_pos h.1]
      exact h.2
  have hGabs : |G| < 1 := by
    rw [show |G| = |(a:ℝ)| * |E| by exact abs_mul _ _]
    have h' := mul_lt_mul_of_pos_left herr_abs hapos
    rw [mul_one_div] at h'
    exact h'.trans_le hr
  have hneg : G < 0 ↔ (Even n ↔ 0 < a) := by
    constructor
    · intro hG
      constructor
      · intro he
        rw [if_pos he] at h
        change (a:ℝ)*E < 0 at hG
        exact_mod_cast pos_of_mul_neg_left hG h.2.le
      · intro hp
        by_contra he
        rw [if_neg he] at h
        have hpR : (0:ℝ) < (a:ℝ) := by exact_mod_cast hp
        exact (not_lt_of_ge (mul_nonneg hpR.le h.1.le)) hG
    · intro he
      by_cases hn : Even n
      · rw [if_pos hn] at h
        have hpR : (0:ℝ) < (a:ℝ) := by exact_mod_cast he.mp hn
        exact mul_neg_of_pos_of_neg hpR h.2
      · rw [if_neg hn] at h
        have ha' : a < 0 := by
          have hh : ¬ 0<a := fun hh => hn (he.mpr hh)
          omega
        have haR : (a:ℝ) < 0 := by exact_mod_cast ha'
        exact mul_neg_of_neg_of_pos haR h.1
  have hGne : G ≠ 0 := mul_ne_zero (by exact_mod_cast ha)
    (by split_ifs at h <;> linarith [h.1, h.2])
  split_ifs with he
  · have hg : G < 0 := hneg.mpr he
    have h1 : ((rationalResidual a m n : ℤ) : ℝ) < 0 := hlo.trans_lt hg
    have h2 : (-1:ℝ) < ((rationalResidual a m n : ℤ) : ℝ)+m :=
      (abs_lt.mp hGabs).1.trans hhi
    have haZ : rationalResidual a m n < 0 := by exact_mod_cast h1
    have hbZ : (-1:ℤ) < rationalResidual a m n + (m:ℤ) := by exact_mod_cast h2
    omega
  · have hg : 0 < G := lt_of_le_of_ne (not_lt.mp (fun hg => he (hneg.mp hg))) hGne.symm
    have h1 : ((rationalResidual a m n : ℤ) : ℝ) < 1 := hlo.trans_lt (abs_lt.mp hGabs).2
    have h2 : (0:ℝ) < ((rationalResidual a m n : ℤ) : ℝ)+m := hg.trans hhi
    have haZ : rationalResidual a m n < 1 := by exact_mod_cast h1
    have hbZ : (0:ℤ) < rationalResidual a m n + (m:ℤ) := by exact_mod_cast h2
    omega


private theorem rationalResidual_eq_of_d (a : ℤ) (m n k : ℕ) (hm : 0 < m)
    (ha : a ≠ 0) (hn : a.natAbs ≤ n+1) (hk : a.natAbs ≤ k+1)
    (he : Even n ↔ Even k) (hd : d m n = d m k) :
    rationalResidual a m n = rationalResidual a m k := by
  let v : ℤ := if (Even k ↔ 0 < a) then (m : ℤ) else (m : ℤ)-1
  have hmem (j : ℕ) (hj : a.natAbs ≤ j+1) (hjE : Even j ↔ Even k) :
      0 ≤ rationalResidual a m j + v ∧ rationalResidual a m j + v < (m : ℤ) := by
    have hb := rationalResidual_bounds a m j hm ha hj
    by_cases h : Even k ↔ 0 < a
    · simp only [v, if_pos h, if_pos (hjE.trans h)] at *
      omega
    · simp only [v, if_neg h, if_neg (fun hj' => h (hjE.symm.trans hj'))] at *
      omega
  have hma := hmem n hn he
  have hmb := hmem k hk Iff.rfl
  have hz : ((rationalResidual a m n + v : ℤ) : ZMod m) = (rationalResidual a m k + v : ℤ) := by
    push_cast
    rw [rationalResidual_cast, rationalResidual_cast, hd]
  have heq := (ZMod.intCast_eq_intCast_iff _ _ _).1 hz
  change (rationalResidual a m n + v) % (m : ℤ) = (rationalResidual a m k + v) % (m : ℤ) at heq
  rw [Int.emod_eq_of_lt hma.1 hma.2, Int.emod_eq_of_lt hmb.1 hmb.2] at heq
  omega

private theorem isUnit_cast_of_coprime (a : ℤ) (m : ℕ) (h : a.natAbs.Coprime m) :
    IsUnit (a : ZMod m) := by
  have hs := (ZMod.isUnit_iff_coprime a.natAbs m).2 h
  have hab : (a.natAbs : ℤ) = a ∨ (a.natAbs : ℤ) = -a := by
    rw [Int.natCast_natAbs]
    by_cases ha : 0 ≤ a
    · exact Or.inl (abs_of_nonneg ha)
    · exact Or.inr (abs_of_neg (lt_of_not_ge ha))
  rcases hab with hab | hab
  · have he := congrArg (fun z : ℤ => (z : ZMod m)) hab
    change (((a.natAbs:ℤ):ZMod m)) = (a:ZMod m) at he
    simp only [Int.cast_natCast] at he
    rwa [he] at hs
  · have he := congrArg (fun z : ℤ => (z : ZMod m)) hab
    change (((a.natAbs:ℤ):ZMod m)) = ((-a:ℤ):ZMod m) at he
    simp only [Int.cast_natCast, Int.cast_neg] at he
    rw [he] at hs
    simpa only [neg_neg] using hs.neg

/-- For a nonzero reduced rational a/m, exactly the common multiples of 2 and m are
eventual periods. The sufficient part holds from every index n with n+1 ≥ |a|. -/
theorem rationalResidual_eventual_period_iff (a : ℤ) (m T : ℕ) (hm : 0 < m)
    (ha : a ≠ 0) (hCop : a.natAbs.Coprime m) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → rationalResidual a m (n+T) = rationalResidual a m n)
      ↔ Even T ∧ m ∣ T := by
  constructor
  · rintro ⟨N,hN⟩
    let K := 2*m*(N+a.natAbs)
    have h2m : 2*m ∣ K := dvd_mul_right _ _
    have hK_N : N ≤ K := by
      have hh : 1 ≤ 2*m := by omega
      apply le_trans (show N ≤ N+a.natAbs by omega)
      simpa only [one_mul] using Nat.mul_le_mul_right (N+a.natAbs) hh
    have hK_abs : a.natAbs ≤ K := by
      have hh : 1 ≤ 2*m := by omega
      apply le_trans (show a.natAbs ≤ N+a.natAbs by omega)
      simpa only [one_mul] using Nat.mul_le_mul_right (N+a.natAbs) hh
    have hKe : Even K := Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd
      ((dvd_mul_right 2 m).trans h2m))
    have hKm : m ∣ K := (dvd_mul_left m 2).trans h2m
    have hUnit := (isUnit_cast_of_coprime a m hCop).neg
    have hD (n : ℕ) : d m (n+T) = d m n := by
      have hEq := hN (n+K) (by omega)
      have h' := congrArg (fun z : ℤ => (z : ZMod m)) hEq
      change (rationalResidual a m (n+K+T) : ZMod m) = (rationalResidual a m (n+K) : ZMod m) at h'
      rw [rationalResidual_cast, rationalResidual_cast,
        show n+K+T = n+T+K by omega, d_periodic m K hKe hKm (n+T),
        d_periodic m K hKe hKm n] at h'
      exact hUnit.mul_right_inj.mp h'
    have hDvd := period_dvd_of_d m T hD
    refine ⟨?_,hDvd⟩
    by_contra hNe
    have hO := Nat.not_even_iff_odd.mp hNe
    have hd2 := dvd_two_of_odd_period_d m T hO hD
    have hcases : m=1 ∨ m=2 := by
      have hh := Nat.le_of_dvd (show 0<2 by decide) hd2
      omega
    rcases hcases with rfl | rfl
    · have hOdd : ¬ Even (K+T) := by
        rw [Nat.even_iff, Nat.add_mod, Nat.even_iff.mp hKe]
        simpa [Nat.even_iff] using hNe
      have hL := rationalResidual_bounds a 1 K (by decide) ha (by omega)
      have hR := rationalResidual_bounds a 1 (K+T) (by decide) ha (by omega)
      have hEq := hN K hK_N
      by_cases ha' : 0 < a
      · simp [hKe, hOdd, ha'] at hL hR
        omega
      · simp [hKe, hOdd, ha'] at hL hR
        omega
    · exact hNe (Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd hDvd))
  · rintro ⟨he,hd⟩
    refine ⟨a.natAbs, ?_⟩
    intro n hn
    apply rationalResidual_eq_of_d a m (n+T) n hm ha (by omega) (by omega)
    · rw [Nat.even_iff, Nat.even_iff, Nat.add_mod, Nat.even_iff.mp he, Nat.add_zero, Nat.mod_mod]
    · exact d_periodic m T he hd n

#print axioms rationalResidual_eventual_period_iff

/-- Reshetnikov's real-floor sequence for q=a/m, without scaling. -/
noncomputable def rationalSequence (a : ℤ) (m n : ℕ) : ℝ :=
  (⌊(a : ℝ) * ((n.factorial : ℝ) * Real.exp (-1)) / m⌋ : ℤ) -
  (a : ℝ) * (numDerangements n : ℝ) / m

private theorem rationalSequence_scale (a : ℤ) (m n : ℕ) (hm : 0 < m) :
    (m:ℝ) * rationalSequence a m n = (rationalResidual a m n : ℝ) := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold rationalSequence rationalResidual
  push_cast
  field_simp [hmR]
  ring

/-- Exact eventual-period classification on the original real-valued sequence q=a/m. -/
theorem rationalSequence_eventual_period_iff (a : ℤ) (m T : ℕ) (hm : 0 < m)
    (ha : a ≠ 0) (hCop : a.natAbs.Coprime m) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → rationalSequence a m (n+T) = rationalSequence a m n)
      ↔ Even T ∧ m ∣ T := by
  rw [← rationalResidual_eventual_period_iff a m T hm ha hCop]
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have he := congrArg (fun x : ℝ => (m:ℝ)*x) (hN n hn)
    change (m:ℝ)*rationalSequence a m (n+T) = (m:ℝ)*rationalSequence a m n at he
    rw [rationalSequence_scale a m _ hm, rationalSequence_scale a m _ hm] at he
    exact_mod_cast he
  · rintro ⟨N,hN⟩
    refine ⟨N,fun n hn => ?_⟩
    apply mul_left_cancel₀ hmR
    rw [rationalSequence_scale a m _ hm, rationalSequence_scale a m _ hm, hN n hn]

/-- The claim of global periodicity for every rational q fails already at q=3. -/
theorem rationalThree_not_periodic (T : ℕ) (hT : 0 < T) :
    ¬ ∀ n : ℕ, 1 ≤ n → rationalSequence 3 1 (n+T) = rationalSequence 3 1 n := by
  intro h
  have hR (n : ℕ) (hn : 1 ≤ n) : rationalResidual 3 1 (n+T) = rationalResidual 3 1 n := by
    have he := congrArg (fun x : ℝ => ((1:ℕ):ℝ)*x) (h n hn)
    change ((1:ℕ):ℝ)*rationalSequence 3 1 (n+T) = ((1:ℕ):ℝ)*rationalSequence 3 1 n at he
    rw [rationalSequence_scale 3 1 _ (by decide), rationalSequence_scale 3 1 _ (by decide)] at he
    exact_mod_cast he
  have hlow : (1:ℝ) / 3 < Real.exp (-1) := by
    have hp := (ratio_bracket 1).1
    have hp' : ratio 3 = (1:ℝ)/3 := by
      have h3 : numDerangements 3 = 2 := by decide
      have hf : Nat.factorial 3 = 6 := by decide
      norm_num [ratio,h3,hf]
    change ratio 3 < Real.exp (-1) at hp
    rwa [hp'] at hp
  have hhigh : Real.exp (-1) < (1:ℝ)/2 := by
    have hp := (ratio_bracket 1).2
    have hp' : ratio 2 = (1:ℝ)/2 := by
      have h2 : numDerangements 2 = 1 := by decide
      have hf : Nat.factorial 2 = 2 := by decide
      norm_num [ratio,h2,hf]
    change Real.exp (-1) < ratio 2 at hp
    rwa [hp'] at hp
  have he : ⌊(3:ℝ)*Real.exp (-1)⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    constructor <;> linarith
  have hv : rationalResidual 3 1 1 = 1 := by
    norm_num [rationalResidual, numDerangements_one, he]
  have hrep : rationalResidual 3 1 (1+T+T) = 1 := by
    rw [hR (1+T) (by omega), hR 1 (by decide), hv]
  have hb := rationalResidual_bounds 3 1 (1+T+T) (by decide) (by decide) (by
    have hh : (3:ℤ).natAbs = 3 := by decide
    rw [hh]
    omega)
  rw [hrep] at hb
  split_ifs at hb <;> omega

#print axioms rationalSequence_eventual_period_iff
#print axioms rationalThree_not_periodic
end DerangementPeriod
