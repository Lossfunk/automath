import SamplingBatches

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

variable {T : Type*}

def meanAt (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (b : ℕ) : ℝ :=
  walk (P.mass i) signed b (fun z => smoothed origin Δ (z/(b:ℝ)))

def correction (origin Δ : ℝ) (b : ℕ) (x y : ℝ) : ℝ :=
  smoothed origin Δ ((x+y)/(2*(b:ℝ))) -
    (smoothed origin Δ (x/(b:ℝ))+smoothed origin Δ (y/(b:ℝ)))/2

theorem correction_expected (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (b : ℕ) :
    walk2 P i b (correction origin Δ b) =
      meanAt P i origin Δ (2*b)-meanAt P i origin Δ b := by
  let f (z : ℝ) := smoothed origin Δ (z/(b:ℝ))
  let g (z : ℝ) := smoothed origin Δ (z/(2*(b:ℝ)))
  have he : correction origin Δ b =
      fun x y => g (x+y)+(-1/2:ℝ)*(f x+f y) := by
    funext x y
    dsimp [correction,f,g]
    ring
  rw [he,walk2_add,walk2_smul,walk2_add,walk2_left,walk2_right,walk2_sum]
  change (walk (P.mass i) signed (2*b) g) + _ = _
  have hg : walk (P.mass i) signed (2*b) g = meanAt P i origin Δ (2*b) := by
    simp only [meanAt,g,Nat.cast_mul,Nat.cast_ofNat]
  rw [hg]
  have hf : walk (P.mass i) signed b f=meanAt P i origin Δ b := rfl
  rw [hf]
  ring

theorem correction_square (origin Δ x y : ℝ) (b : ℕ) :
    (correction origin Δ b x y)^2 ≤ (x-y)^4/((b:ℝ)^4*Δ^4) := by
  have he : ((x+y)/(2*(b:ℝ)))=(x/(b:ℝ)+y/(b:ℝ))/2 := by ring
  have hz : (x/(b:ℝ)-y/(b:ℝ))/Δ=(x-y)/((b:ℝ)*Δ) := by
    rw [← sub_div,div_div]
  have h : |correction origin Δ b x y| ≤ ((x-y)/((b:ℝ)*Δ))^2 := by
    unfold correction
    rw [he,← hz]
    exact smooth_antithetic origin Δ _ _
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hm : (((x-y)/((b:ℝ)*Δ))^2)^2=(x-y)^4/((b:ℝ)^4*Δ^4) := by
    rw [← pow_mul, div_pow, mul_pow]
  rwa [sq_abs,hm] at h'

theorem correction_second (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (b : ℕ) :
    walk2 P i b (fun x y => (correction origin Δ b x y)^2) ≤
      (12*(b:ℝ)^2*(discordance P i)^2+8*(b:ℝ)*discordance P i)/((b:ℝ)^4*Δ^4) := by
  let c := (((b:ℝ)^4*Δ^4))⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (by positivity) (by positivity))
  calc
    _ ≤ walk2 P i b (fun x y => c*(x-y)^4) := by
      apply walk2_le
      intro x y
      simpa only [c,div_eq_mul_inv,mul_comm] using correction_square origin Δ x y b
    _ = c*walk (pairMass P i) diffVal b (fun z => z^4) := by
      rw [walk2_smul,walk2_diff P i b (fun z => z^4)]
    _ ≤ _ := by
      simpa only [c,div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left (diff_walk_fourth_le P i b) hc

end PairedDiscordance
#print axioms PairedDiscordance.correction_expected
#print axioms PairedDiscordance.correction_second
