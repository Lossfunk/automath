import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace PairedDiscordance

def posSquare (x : ℝ) : ℝ := (max x 0)^2
def posSlope (x : ℝ) : ℝ := 2*max x 0

theorem pos_remainder (x y : ℝ) :
    0 ≤ posSquare y-posSquare x-posSlope x*(y-x) ∧
      posSquare y-posSquare x-posSlope x*(y-x) ≤ (y-x)^2 := by
  unfold posSquare posSlope
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp only [max_eq_left hx,max_eq_left hy]
    constructor <;> nlinarith only [sq_nonneg (y-x)]
  · simp only [max_eq_left hx,max_eq_right hy]
    have hm := mul_nonpos_of_nonneg_of_nonpos hx hy
    constructor <;> nlinarith only [hm,sq_nonneg x,sq_nonneg y]
  · simp only [max_eq_right hx,max_eq_left hy]
    have hm := mul_nonpos_of_nonpos_of_nonneg hx hy
    constructor <;> nlinarith only [hm,sq_nonneg x,sq_nonneg y]
  · simp only [max_eq_right hx,max_eq_right hy]
    constructor <;> nlinarith only [sq_nonneg (y-x)]

def ramp (x : ℝ) : ℝ := 2*posSquare x - 4*posSquare (x-1/2) + 2*posSquare (x-1)
def rampSlope (x : ℝ) : ℝ := 2*posSlope x - 4*posSlope (x-1/2) + 2*posSlope (x-1)

theorem ramp_low (x : ℝ) (h : x ≤ 0) : ramp x = 0 := by
  unfold ramp posSquare
  rw [max_eq_right h,max_eq_right (by linarith : x-1/2≤0),max_eq_right (by linarith : x-1≤0)]
  norm_num

theorem ramp_high (x : ℝ) (h : 1 ≤ x) : ramp x = 1 := by
  unfold ramp posSquare
  rw [max_eq_left (by linarith : 0≤x),max_eq_left (by linarith : 0≤x-1/2),
    max_eq_left (by linarith : 0≤x-1)]
  ring

theorem ramp_unit (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 := by
  by_cases h : x ≤ 0
  · simp [ramp_low x h]
  by_cases h' : 1 ≤ x
  · simp [ramp_high x h']
  have hx : 0 ≤ x := le_of_lt (lt_of_not_ge h)
  have hx' : x ≤ 1 := le_of_lt (lt_of_not_ge h')
  unfold ramp posSquare
  rw [max_eq_left hx,max_eq_right (by linarith : x-1≤0)]
  by_cases hh : x ≤ 1/2
  · rw [max_eq_right (by linarith : x-1/2≤0)]
    have hs := mul_nonneg hx (show 0≤1/2-x by linarith)
    constructor <;> nlinarith only [hs,sq_nonneg x,hh]
  · rw [max_eq_left (by linarith : 0≤x-1/2)]
    have hs := mul_nonneg (show 0≤1-x by linarith) (show 0≤x-1/2 by linarith)
    constructor <;> nlinarith only [hs,sq_nonneg (x-1), not_le.mp hh]

theorem ramp_remainder (x y : ℝ) :
    |ramp y-ramp x-rampSlope x*(y-x)| ≤ 4*(y-x)^2 := by
  have a := pos_remainder x y
  have b := pos_remainder (x-1/2) (y-1/2)
  have c := pos_remainder (x-1) (y-1)
  rw [show y-1/2-(x-1/2)=y-x by ring] at b
  rw [show y-1-(x-1)=y-x by ring] at c
  unfold ramp rampSlope
  exact abs_le.mpr ⟨by linarith only [a.1,b.2,c.1],by linarith only [a.2,b.1,c.2]⟩

def smoothed (origin Δ x : ℝ) : ℝ := ramp ((x-origin)/Δ)
def smoothSlope (origin Δ x : ℝ) : ℝ := rampSlope ((x-origin)/Δ)/Δ

theorem smooth_remainder (origin Δ x y : ℝ) :
    |smoothed origin Δ y-smoothed origin Δ x-smoothSlope origin Δ x*(y-x)| ≤
      4*((y-x)/Δ)^2 := by
  have h := ramp_remainder ((x-origin)/Δ) ((y-origin)/Δ)
  unfold smoothed smoothSlope
  rw [div_mul_eq_mul_div, mul_div_assoc]
  simpa only [← sub_div,show y-origin-(x-origin)=y-x by ring] using h

theorem smooth_antithetic (origin Δ x y : ℝ) :
    |smoothed origin Δ ((x+y)/2) -
      (smoothed origin Δ x+smoothed origin Δ y)/2| ≤ ((x-y)/Δ)^2 := by
  let mid := (x+y)/2
  have h1 := abs_le.mp (smooth_remainder origin Δ mid x)
  have h2 := abs_le.mp (smooth_remainder origin Δ mid y)
  have hh : 4*((x-mid)/Δ)^2 = ((x-y)/Δ)^2 := by
    rw [show x-mid=(x-y)/2 by dsimp [mid]; ring]
    rw [div_right_comm,div_pow]
    ring
  have hh' : 4*((y-mid)/Δ)^2 = ((x-y)/Δ)^2 := by
    rw [show y-mid=-(x-y)/2 by dsimp [mid]; ring]
    rw [div_right_comm,div_pow,neg_div,neg_sq]
    ring
  rw [hh] at h1
  rw [hh'] at h2
  have hl : smoothSlope origin Δ mid*(x-mid)+smoothSlope origin Δ mid*(y-mid)=0 := by
    dsimp [mid]; ring
  change |smoothed origin Δ mid- (smoothed origin Δ x+smoothed origin Δ y)/2| ≤ _
  exact abs_le.mpr ⟨by linarith only [h1.2,h2.2,hl],by linarith only [h1.1,h2.1,hl]⟩

def below (τ Δ x : ℝ) := smoothed τ Δ x
def above (τ Δ x : ℝ) := smoothed (τ-Δ) Δ x

theorem envelopes (τ Δ x : ℝ) (hd : 0 < Δ) :
    below τ Δ x ≤ (if τ<x then (1:ℝ) else 0) ∧
      (if τ<x then (1:ℝ) else 0) ≤ above τ Δ x ∧
      0 ≤ above τ Δ x-below τ Δ x ∧
      above τ Δ x-below τ Δ x ≤ (if |x-τ|≤Δ then 1 else 0) := by
  have hb := ramp_unit ((x-τ)/Δ)
  have ha := ramp_unit ((x-(τ-Δ))/Δ)
  have lo (h : x ≤ τ) : below τ Δ x=0 := ramp_low _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hi (h : τ ≤ x) : above τ Δ x=1 := ramp_high _ ((le_div_iff₀ hd).mpr (by linarith))
  have hpair : below τ Δ x ≤ (if τ<x then (1:ℝ) else 0) ∧
      (if τ<x then (1:ℝ) else 0) ≤ above τ Δ x := by
    by_cases h : τ<x
    · rw [if_pos h,hi h.le]; exact ⟨hb.2,le_rfl⟩
    · rw [if_neg h,lo (le_of_not_gt h)]; exact ⟨le_rfl,ha.1⟩
  refine ⟨hpair.1,hpair.2,sub_nonneg.mpr (hpair.1.trans hpair.2),?_⟩
  by_cases h : |x-τ|≤Δ
  · simp only [h,if_true]
    exact sub_le_self _ hb.1 |>.trans ha.2
  · simp only [h,if_false]
    rcases lt_abs.mp (lt_of_not_ge h) with hh | hh
    · rw [hi (by linarith)]
      have eq : below τ Δ x=1 := ramp_high _ ((le_div_iff₀ hd).mpr (by linarith))
      simp [eq]
    · rw [lo (by linarith)]
      have eq : above τ Δ x=0 := ramp_low _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
      simp [eq]

end PairedDiscordance
#print axioms PairedDiscordance.smooth_antithetic
#print axioms PairedDiscordance.envelopes

