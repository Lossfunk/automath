import TieWidth
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

def posterior (a x y : ℝ) : ℝ :=
  if x+y=0 then a else a*x/(a*x+(1-a)*y)

theorem posterior_interval (a x y : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ posterior a x y ∧ posterior a x y ≤ 1 := by
  unfold posterior
  split_ifs with h
  · exact ⟨ha.le,ha'.le⟩
  · have hd : 0 < a*x+(1-a)*y := by
      rcases hx.eq_or_lt with hx0 | hx0
      · have hy0 : 0 < y := by
          by_contra! hn
          exact h (by linarith)
        have H := mul_pos (sub_pos.mpr ha') hy0
        nlinarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ha hx0) (mul_nonneg (sub_nonneg.mpr ha'.le) hy)
    exact ⟨div_nonneg (mul_nonneg ha.le hx) hd.le,
      (div_le_one hd).mpr (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha'.le) hy))⟩

theorem symmetric_posterior_gap (a x y : ℝ) (ha : 1/2 ≤ a) (ha' : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ posterior a x y - posterior (1-a) x y ∧
    posterior a x y - posterior (1-a) x y ≤ 2*a-1 := by
  have ha0 : 0 < a := by linarith
  have hb : 0 < 1-a := sub_pos.mpr ha'
  have hg : 0 ≤ 2*a-1 := by linarith
  unfold posterior
  by_cases h : x+y=0
  · simp only [h, if_true]; constructor <;> linarith
  · simp only [h, if_false]
    have pos (c : ℝ) (hc : 0 < c) (hd : 0 < 1-c) : 0 < c*x+(1-c)*y := by
      rcases hx.eq_or_lt with hx0 | hx0
      · have hy0 : 0 < y := by
          by_contra! hn
          exact h (by linarith)
        have H := mul_pos hd hy0
        nlinarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hc hx0) (mul_nonneg hd.le hy)
    have h₁ := pos a ha0 hb
    have h₂ := pos (1-a) hb (by linarith)
    let d := (a*x+(1-a)*y)*((1-a)*x+(1-(1-a))*y)
    have hd : 0 < d := mul_pos h₁ h₂
    have he : a*x/(a*x+(1-a)*y) - (1-a)*x/((1-a)*x+(1-(1-a))*y) = (2*a-1)*(x*y)/d := by
      dsimp only [d]
      rw [div_sub_div _ _ h₁.ne' h₂.ne']
      congr 1
      ring
    rw [he]
    have hd' : d=x*y+a*(1-a)*(x-y)^2 := by dsimp only [d]; ring
    refine ⟨div_nonneg (mul_nonneg hg (mul_nonneg hx hy)) hd.le, (div_le_iff₀ hd).mpr ?_⟩
    apply mul_le_mul_of_nonneg_left _ hg
    rw [hd']
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha0.le hb.le) (sq_nonneg _))

end PairedDiscordance
#print axioms PairedDiscordance.symmetric_posterior_gap
