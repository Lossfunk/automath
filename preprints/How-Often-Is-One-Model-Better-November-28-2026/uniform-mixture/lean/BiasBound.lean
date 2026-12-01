import OutcomeMoments
import Ramp

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

variable {A : Type*} [Fintype A]

theorem walk_center (p x : A → ℝ) (μ : ℝ) (b : ℕ) (f : ℝ → ℝ) :
    walk p x b f =
      walk p (fun o => x o-μ) b (fun z => f (z+(b:ℝ)*μ)) := by
  induction b generalizing f with
  | zero => simp [walk]
  | succ b ih =>
    simp only [walk, Nat.cast_succ]
    apply Finset.sum_congr rfl
    intro o _
    rw [ih]
    congr 2
    funext z
    congr 1
    ring

theorem walk_affine_quadratic (p x : A → ℝ) (hp : (∑ o,p o)=1)
    (hμ : (∑ o,p o*x o)=0) (v : ℝ) (hv : (∑ o,p o*(x o)^2)=v)
    (b : ℕ) (c d e : ℝ) :
    walk p x b (fun z => c+d*z+e*z^2) = c+e*((b:ℝ)*v) := by
  rw [walk_add p x b _ (fun z => e*z^2),walk_add p x b (fun _ => c) (fun z => d*z),
    walk_smul,walk_smul,walk_const p x hp,walk_mean p x hp _ hμ,walk_second p x hp hμ v hv]
  ring

theorem smooth_bias_bound {T : Type*} (P : OutcomeLaw T) (i : T)
    (origin Δ : ℝ) (hΔ : 0 < Δ) (b : ℕ) (hb : 0 < b) :
    |walk (P.mass i) signed b (fun z => smoothed origin Δ (z/(b:ℝ))) -
      smoothed origin Δ (pairedMean P i)| ≤ 4*discordance P i/((b:ℝ)*Δ^2) := by
  let μ := pairedMean P i
  let v := discordance P i
  let x : Outcome → ℝ := fun o => signed o-μ
  let s := smoothed origin Δ μ
  let d := smoothSlope origin Δ μ/(b:ℝ)
  let e := 4/((b:ℝ)^2*Δ^2)
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  rw [walk_center _ _ μ]
  have hfun (z : ℝ) : (z+(b:ℝ)*μ)/(b:ℝ)=μ+z/(b:ℝ) := by
    rw [add_div,mul_comm (b:ℝ),mul_div_cancel_right₀ _ hb'.ne',add_comm]
  simp only [hfun]
  let F (z : ℝ) := smoothed origin Δ (μ+z/(b:ℝ))
  have env (z : ℝ) : s+d*z+(-e)*z^2 ≤ F z ∧ F z ≤ s+d*z+e*z^2 := by
    have H := abs_le.mp (smooth_remainder origin Δ μ (μ+z/(b:ℝ)))
    rw [show μ+z/(b:ℝ)-μ=z/(b:ℝ) by ring] at H
    have h₁ : 4*(z/(b:ℝ)/Δ)^2=e*z^2 := by
      dsimp only [e]; rw [div_div,div_pow,mul_pow]; ring
    have h₂ : smoothSlope origin Δ μ*(z/(b:ℝ))=d*z := by
      dsimp [d]; ring
    rw [h₁,h₂] at H
    change s+d*z+(-e)*z^2 ≤ F z ∧ F z ≤ s+d*z+e*z^2
    dsimp only [F,s] at *
    exact ⟨by linarith only [H.1],by linarith only [H.2]⟩
  have hlo := walk_le (P.mass i) x (P.nonneg i) b _ _ (fun z => (env z).1)
  have hhi := walk_le (P.mass i) x (P.nonneg i) b _ _ (fun z => (env z).2)
  have M : (∑ o,P.mass i o*x o)=0 := centered_mean_zero P i
  have V : (∑ o,P.mass i o*(x o)^2)=v-μ^2 := centered_second P i
  rw [walk_affine_quadratic _ _ (P.total i) M _ V] at hlo hhi
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hs := mul_le_mul_of_nonneg_left (show v-μ^2≤v by nlinarith only [sq_nonneg μ])
    (mul_nonneg he hb'.le)
  have hform : e*((b:ℝ)*v)=4*v/((b:ℝ)*Δ^2) := by
    dsimp only [e]; field_simp [hb'.ne',hΔ.ne']; ring
  change |walk (P.mass i) x b F-s| ≤ 4*v/((b:ℝ)*Δ^2)
  rw [← hform]
  exact abs_le.mpr ⟨by nlinarith only [hlo,hs],by nlinarith only [hhi,hs]⟩

end PairedDiscordance
#print axioms PairedDiscordance.smooth_bias_bound
