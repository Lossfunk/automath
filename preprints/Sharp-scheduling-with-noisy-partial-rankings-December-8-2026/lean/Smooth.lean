import Finish

noncomputable section
namespace RankTransfer

def clip (x : ℝ) := max 0 (min 1 x)

def jitterCDF (b z : ℝ) :=
  if z = 0 then (if 0 < b then 1 else 0) else clip (50*(b/z-1))

lemma clip_nonneg (x : ℝ) : 0 ≤ clip x := le_max_left _ _
lemma clip_le_one (x : ℝ) : clip x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
lemma clip_mono : Monotone clip :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma clip_le_add {x y : ℝ} (h : y ≤ x) : clip x ≤ clip y + (x-y) := by
  have h' : 0 ≤ x-y := sub_nonneg.mpr h
  unfold clip
  apply max_le
  · linarith [le_max_left (0:ℝ) (min 1 y)]
  by_cases hy : 1 ≤ y
  · rw [min_eq_left hy]
    linarith [min_le_left (1:ℝ) x, le_max_right (0:ℝ) 1]
  · rw [min_eq_right (le_of_not_ge hy)]
    linarith [min_le_right (1:ℝ) x, le_max_right (0:ℝ) y]

theorem cdf_bounds (b z : ℝ) : 0 ≤ jitterCDF b z ∧ jitterCDF b z ≤ 1 := by
  unfold jitterCDF
  split_ifs
  · norm_num
  · norm_num
  · exact ⟨clip_nonneg _,clip_le_one _⟩

theorem cdf_ordered {b z z' : ℝ} (hb : 0 ≤ b) (hz : 0 < z) (hzz : z ≤ z') :
    |jitterCDF b z - jitterCDF b z'| ≤ 51*(z'-z)/z := by
  have hz' := hz.trans_le hzz
  have hr : b/z' ≤ b/z := div_le_div_of_nonneg_left hb hz hzz
  have hmo : clip (50*(b/z'-1)) ≤ clip (50*(b/z-1)) := clip_mono (by linarith)
  rw [jitterCDF, jitterCDF, if_neg hz.ne', if_neg hz'.ne',
      abs_of_nonneg (sub_nonneg.mpr hmo)]
  by_cases hs : (51/50:ℝ) ≤ b/z'
  · have h1 : 1 ≤ 50*(b/z'-1) := by linarith
    have h2 : 1 ≤ 50*(b/z-1) := by linarith
    unfold clip
    simp only [min_eq_left h1, min_eq_left h2, sub_self]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hzz)) hz.le
  · have hlim : b/z' ≤ 51/50 := (lt_of_not_ge hs).le
    have hd : clip (50*(b/z-1)) - clip (50*(b/z'-1)) ≤ 50*(b/z-b/z') := by
      have h := clip_le_add (show 50*(b/z'-1) ≤ 50*(b/z-1) by linarith)
      linarith
    apply hd.trans
    have he : 50*(b/z-b/z') = (50*(b/z'))*(z'-z)/z := by
      field_simp [hz.ne',hz'.ne']
      ring
    rw [he]
    apply div_le_div_of_nonneg_right _ hz.le
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hzz)

theorem cdf_weight {b a a' z z' : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hz : a/400 ≤ z) (hz' : a'/400 ≤ z') :
    |min a a' * (jitterCDF b z - jitterCDF b z')| ≤ 20400*|z-z'| := by
  wlog ho : z ≤ z' generalizing a a' z z'
  · have h := this ha' ha hz' hz (le_of_not_ge ho)
    simpa only [min_comm a' a, ← neg_sub (jitterCDF b z) (jitterCDF b z'),
      ← neg_sub z z', mul_neg, abs_neg] using h
  have hp : 0 ≤ min a a' := le_min ha ha'
  have hf : min a a' ≤ 400*z := by
    linarith [min_le_left a a']
  by_cases h0 : z≤0
  · have he : min a a'=0 := le_antisymm (by linarith) hp
    rw [he, zero_mul, abs_zero]
    positivity
  have hpos : 0 < z := lt_of_not_ge h0
  rw [abs_mul, abs_of_nonneg hp, abs_of_nonpos (sub_nonpos.mpr ho)]
  calc
    _ ≤ min a a' * (51*(z'-z)/z) :=
      mul_le_mul_of_nonneg_left (cdf_ordered hb hpos ho) hp
    _ ≤ (400*z) * (51*(z'-z)/z) :=
      mul_le_mul_of_nonneg_right hf (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ho)) hpos.le)
    _ = _ := by field_simp [hpos.ne']; ring

theorem expected_penalty_lipschitz {b a a' z z' : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hz : a/400 ≤ z) (hz' : a'/400 ≤ z') :
    |a*jitterCDF b z-a'*jitterCDF b z'| ≤ |a-a'|+20400*|z-z'| := by
  let p := min a a'
  let g := jitterCDF b z
  let g' := jitterCDF b z'
  have hp : 0 ≤ p := le_min ha ha'
  have hx : |p*(g-g')| ≤ 20400*|z-z'| := cdf_weight hb ha ha' hz hz'
  have hg := cdf_bounds b z
  have hg' := cdf_bounds b z'
  change 0 ≤ g ∧ g ≤ 1 at hg
  change 0 ≤ g' ∧ g' ≤ 1 at hg'
  have h₁ : |(a-p)*g| ≤ a-p := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) hg.1)]
    have h := mul_le_mul_of_nonneg_left hg.2 (sub_nonneg.mpr (min_le_left a a'))
    simpa using h
  have h₂ : |(a'-p)*g'| ≤ a'-p := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) hg'.1)]
    have h := mul_le_mul_of_nonneg_left hg'.2 (sub_nonneg.mpr (min_le_right a a'))
    simpa using h
  have h₃ : a-p+(a'-p) = |a-a'| := by
    rcases le_total a a' with hh|hh
    · simp [p,min_eq_left hh,abs_of_nonpos (sub_nonpos.mpr hh)]
    · simp [p,min_eq_right hh,abs_of_nonneg (sub_nonneg.mpr hh)]
  change |a*g-a'*g'| ≤ _
  rw [show a*g-a'*g'=((a-p)*g+p*(g-g'))+(-((a'-p)*g')) by ring]
  have h := abs_add_le ((a-p)*g+p*(g-g')) (-((a'-p)*g'))
  rw [abs_neg] at h
  linarith [abs_add_le ((a-p)*g) (p*(g-g'))]

#print axioms cdf_ordered
#print axioms expected_penalty_lipschitz
end RankTransfer
