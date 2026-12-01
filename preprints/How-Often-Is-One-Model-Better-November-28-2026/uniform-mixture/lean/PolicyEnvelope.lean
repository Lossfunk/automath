import Ramp

noncomputable section
namespace UniformPolicy
open PairedDiscordance

def mix (t a b : ℝ) : ℝ := (1-t)*a + t*b
def correction (origin width x y : ℝ) : ℝ :=
  smoothed origin width ((x+y)/2) -
    (smoothed origin width x+smoothed origin width y)/2

theorem abs_mix (t a b : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |mix t a b| ≤ max |a| |b| := by
  have ht : 0 ≤ 1-t := sub_nonneg.mpr h1
  calc
    |mix t a b| ≤ |(1-t)*a| + |t*b| := abs_add_le ..
    _ = (1-t)*|a| + t*|b| := by simp [abs_mul,abs_of_nonneg ht,abs_of_nonneg h0]
    _ ≤ (1-t)*max |a| |b| + t*max |a| |b| := by
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ht)
        (mul_le_mul_of_nonneg_left (le_max_right ..) h0)
    _ = max |a| |b| := by ring

theorem correction_affine_envelope (origin Δ t x₀ x₁ y₀ y₁ : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |correction origin Δ (mix t x₀ x₁) (mix t y₀ y₁)| ≤
      (max |(x₀-y₀)/Δ| |(x₁-y₁)/Δ|)^2 := by
  have h₀ := smooth_antithetic origin Δ (mix t x₀ x₁) (mix t y₀ y₁)
  have h₁ := abs_mix t ((x₀-y₀)/Δ) ((x₁-y₁)/Δ) h0 h1
  have he : mix t ((x₀-y₀)/Δ) ((x₁-y₁)/Δ) =
      (mix t x₀ x₁-mix t y₀ y₁)/Δ := by
    unfold mix
    simp only [sub_div, mul_div_assoc]
    ring
  rw [he] at h₁
  unfold correction
  apply h₀.trans
  rw [← sq_abs ((mix t x₀ x₁-mix t y₀ y₁)/Δ)]
  exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2

theorem squared_correction_cost (origin Δ t x₀ x₁ y₀ y₁ : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    correction origin Δ (mix t x₀ x₁) (mix t y₀ y₁) ^ 2 ≤
      ((x₀-y₀)/Δ)^4 + ((x₁-y₁)/Δ)^4 := by
  rw [← sq_abs (correction ..)]
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (correction_affine_envelope origin Δ t x₀ x₁ y₀ y₁ h0 h1) 2
  refine h.trans ?_
  rcases le_total |(x₀-y₀)/Δ| |(x₁-y₁)/Δ| with hle | hle
  · rw [max_eq_right hle, ← pow_mul]
    simpa only [show 2 * 2 = (4:ℕ) by decide, pow_abs,
      abs_of_nonneg (by positivity : 0 ≤ ((x₁-y₁)/Δ)^4)] using
      le_add_of_nonneg_left (show 0 ≤ ((x₀-y₀)/Δ)^4 by positivity) (a:=((x₁-y₁)/Δ)^4)
  · rw [max_eq_left hle, ← pow_mul]
    simpa only [show 2 * 2 = (4:ℕ) by decide, pow_abs,
      abs_of_nonneg (by positivity : 0 ≤ ((x₀-y₀)/Δ)^4)] using
      le_add_of_nonneg_right (show 0 ≤ ((x₁-y₁)/Δ)^4 by positivity) (a:=((x₀-y₀)/Δ)^4)

end UniformPolicy
#print axioms UniformPolicy.correction_affine_envelope
#print axioms UniformPolicy.squared_correction_cost

