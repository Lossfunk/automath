import SquareRootGap

namespace FractionalSplits.Randomized
open Real
noncomputable section

/-- Inverse of the exact margin: at small error, the hard dimension can
grow as epsilon^(-2) / log(1/epsilon), subject to length and label budgets. -/
theorem square_root_gap_regime {d : ℕ} (hd : 0 < d) {ε : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ log (1/ε))
    (hDim : (d:ℝ) ≤ (log 2)^2 / (1000 * ε^2 * log (1/ε))) :
    ε < 2*log 2/(9*sqrt ((2*(d:ℝ))*log (6*(d:ℝ)))) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hL' : 0 < log (1/ε) := by linarith
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h2' : log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hx : (d:ℝ)*(1000*ε^2*log (1/ε)) ≤ (log 2)^2 :=
    (le_div_iff₀ (by positivity)).mp hDim
  have hxe : (d:ℝ)*(1000*ε^2) ≤ (log 2)^2 := by
    apply le_trans _ hx
    calc
      _ = (d:ℝ)*(1000*ε^2)*1 := by ring
      _ ≤ _ := by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hL (show 0 ≤ (d:ℝ)*(1000*ε^2) by positivity)
  have hdp : (6*(d:ℝ))*ε^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h2' h2.le]
  have hp : 6*(d:ℝ) ≤ (1/ε)^2 := by
    rw [div_pow,one_pow]
    exact (le_div_iff₀ (by positivity)).mpr hdp
  have hl : log (6*(d:ℝ)) ≤ 2*log (1/ε) := by
    have hh := Real.log_le_log (by positivity : (0:ℝ) < 6*d) hp
    rwa [Real.log_pow, Nat.cast_ofNat] at hh
  have hlog : 0 < log (6*(d:ℝ)) := Real.log_pos (by linarith)
  have hs : 0 < (2*(d:ℝ))*log (6*(d:ℝ)) := by positivity
  apply (lt_div_iff₀ (by positivity)).mpr
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hs.le]
  have hprod := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(d:ℝ)*ε^2 by positivity)
  nlinarith only [hprod,hx,sq_pos_of_pos h2]

#print axioms square_root_gap_regime
end
end FractionalSplits.Randomized
