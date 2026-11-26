import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace SharpNoncyclic

def D2 (a b : ℝ) : ℝ := a * b * (a-b)^2

def D3 (a b c : ℝ) : ℝ := D2 a b + D2 a c + D2 b c

theorem D2_moment (a b : ℝ) :
    D2 a b = (a+b)*(a^3+b^3)-(a^2+b^2)^2 := by unfold D2; ring

theorem D3_moment (a b c : ℝ) :
    D3 a b c = (a+b+c)*(a^3+b^3+c^3)-(a^2+b^2+c^2)^2 := by unfold D3 D2; ring

theorem D3_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ D3 a b c := by unfold D3 D2; positivity

noncomputable def K (δ : ℝ) : ℝ := 5 + 2*δ - 2/δ + 4/δ^2

def A (h w : ℝ) : ℝ := h*w*(h-w)^2+h^2-3*h*w+4*w^2-4

def cubic (c : ℝ) : ℝ := 4*c^3-59*c^2+362*c-1251

theorem delta_exists : ∃ δ : ℝ, 1 ≤ δ ∧ δ ≤ 2 ∧ δ^3+δ=4 := by
  let f : ℝ → ℝ := fun t => t^3+t
  have hf : Continuous f := by unfold f; fun_prop
  have hin : (4:ℝ) ∈ Set.Icc (f 1) (f 2) := by norm_num [f]
  obtain ⟨δ, hδ, he⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num) hf.continuousOn hin
  exact ⟨δ, hδ.1, hδ.2, he⟩

theorem K_cubic (δ : ℝ) (hd : 0 < δ) (hδ : δ^3+δ=4) : cubic (K δ) = 0 := by
  have hK : K δ = 5 + 3*δ - 1/δ := by
    unfold K
    field_simp [hd.ne']
    linear_combination (-δ^2)*hδ
  have hid : cubic (5 + 3*δ - 1/δ) =
      (δ^3+δ-4)*(108*δ^3+9*δ^2+1)/δ^3 := by
    unfold cubic
    field_simp [hd.ne']
    ring
  rw [hK, hid, hδ]
  ring

theorem cubic_root_unique {x y : ℝ} (hx : cubic x = 0) (hy : cubic y = 0) : x = y := by
  have hpos : 0 < 4*(x^2+x*y+y^2)-59*(x+y)+362 := by
    nlinarith [sq_nonneg (6*(x+y)-59), sq_nonneg (x-y)]
  have hf : cubic x - cubic y =
      (x-y)*(4*(x^2+x*y+y^2)-59*(x+y)+362) := by unfold cubic; ring
  rw [hx,hy,sub_self,eq_comm] at hf
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hpos.ne')

theorem branch_plus_identity (δ w d : ℝ) (hd : 0 < δ) (hδ : δ^3+δ=4) :
    A (w+d) w - K δ*d^2 =
      (w-2)*((w+2)*(d^2+2)+d^3-d) + (d-δ)^2*(2*d+4/δ^2) := by
  unfold A K
  field_simp [hd.ne']
  linear_combination (2*d*(d-δ)*δ^3)*hδ

theorem branch_plus_bound (δ w d : ℝ) (hd : 0 < δ) (hδ : δ^3+δ=4)
    (hw : 2 ≤ w) (hp : 0 ≤ d) :
    K δ*d^2 ≤ A (w+d) w := by
  have ht : 0 ≤ (w+2)*(d^2+2)+d^3-d := by
    have M : 4*(d^2+2) ≤ (w+2)*(d^2+2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [pow_nonneg hp 3, sq_nonneg (d - 1/8)]
  have h₁ := mul_nonneg (sub_nonneg.mpr hw) ht
  have h₂ : 0 ≤ (d-δ)^2*(2*d+4/δ^2) := by positivity
  have h := add_nonneg h₁ h₂
  rw [← branch_plus_identity δ w d hd hδ] at h
  exact sub_nonneg.mp h

theorem K_le_nine (δ : ℝ) (hd : 0 < δ) (hδ : δ^3+δ=4) : K δ ≤ 9 := by
  have h := branch_plus_bound δ 2 1 hd hδ (by norm_num) (by norm_num)
  norm_num [A] at h
  exact h

theorem branch_minus_bound (b e : ℝ) (hb : 0 ≤ b) (he : 0 ≤ e) :
    9*e^2 ≤ A (b+2) (b+2+e) := by
  have he' : 0 ≤ 2*e^2-e+10 := by nlinarith [sq_nonneg (e-1/4)]
  have h : A (b+2) (b+2+e) - 9*e^2 =
      b^2*e^2+2*b^2+b*e^3+4*b*e^2+5*b*e+8*b+e*(2*e^2-e+10)+4 := by
    unfold A
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem reduced_bound (δ h w : ℝ) (hd : 0 < δ) (hδ : δ^3+δ=4)
    (hh : 2 ≤ h) (hw : 2 ≤ w) : K δ*(h-w)^2 ≤ A h w := by
  by_cases hle : w ≤ h
  · have he := branch_plus_bound δ w (h-w) hd hδ hw (sub_nonneg.mpr hle)
    convert he using 2; ring
  · have he := branch_minus_bound (h-2) (w-h) (sub_nonneg.mpr hh) (sub_nonneg.mpr (le_of_not_ge hle))
    have hk := mul_le_mul_of_nonneg_right (K_le_nine δ hd hδ) (sq_nonneg (h-w))
    apply hk.trans
    convert he using 2 <;> ring

theorem reduced_eq (δ : ℝ) (hd : 0 < δ) (hδ : δ^3+δ=4) :
    A (2+δ) 2 = K δ*δ^2 := by
  have h := branch_plus_identity δ 2 δ hd hδ
  norm_num at h
  exact sub_eq_zero.mp h

theorem D3_reduction (r u : ℝ) (hr : r ≠ 0) :
    D3 1 u (r^2) = r^4*A (r+1/r) (u/r) := by
  unfold D3 D2 A
  field_simp [hr]
  ring

theorem D2_reduction (s t r : ℝ) (hr : r ≠ 0) (hst : s*t=r^2) :
    D2 1 s * D2 1 t = r^4*((r+1/r)-(s+t)/r)^2 := by
  have hleft : D2 1 s * D2 1 t = (s*t)*((1-s)*(1-t))^2 := by unfold D2; ring
  have hright : r^4*((r+1/r)-(s+t)/r)^2 = r^2*(1-(s+t)+r^2)^2 := by
    field_simp [hr]
    ring
  rw [hleft, hright]
  rw [show (1-s)*(1-t)=1-(s+t)+s*t by ring, hst]

theorem two_le_H (r : ℝ) (hr : 0 < r) : 2 ≤ r+1/r := by
  have h : 2-r ≤ 1/r := (le_div_iff₀ hr).mpr (by nlinarith [sq_nonneg (r-1)])
  linarith

theorem two_le_W (s t r : ℝ) (hr : 0 < r) (hst : s*t=r^2)
    (hs : 0 < s) (ht : 0 < t) : 2 ≤ (s+t)/r := by
  apply (le_div_iff₀ hr).mpr
  by_contra! h
  have hs' : 0 ≤ s+t := by positivity
  have h' : (s+t)^2 < (2*r)^2 := by
    calc
      _ ≤ (s+t)*(2*r) := by nlinarith [mul_nonneg hs' (sub_nonneg.mpr h.le)]
      _ < _ := by nlinarith [mul_pos (show 0 < 2*r by positivity) (sub_pos.mpr h)]
  nlinarith [sq_nonneg (s-t)]

theorem normalized_bound (δ s t : ℝ) (hd : 0 < δ) (hδ : δ^3+δ=4)
    (hs : 0 < s) (ht : 0 < t) :
    K δ*D2 1 s*D2 1 t ≤ D3 1 (s+t) (s*t) := by
  let r := Real.sqrt (s*t)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hs ht)
  have hst : s*t=r^2 := (Real.sq_sqrt (mul_nonneg hs.le ht.le)).symm
  have h := reduced_bound δ (r+1/r) ((s+t)/r) hd hδ
    (two_le_H r hr) (two_le_W s t r hr hst hs ht)
  rw [show K δ*D2 1 s*D2 1 t = K δ*(D2 1 s*D2 1 t) by ring,
      D2_reduction s t r hr.ne' hst, hst, D3_reduction r _ hr.ne']
  have hscaled := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le 4)
  convert hscaled using 1; ring

theorem noncyclic_bound (δ a b c d : ℝ) (hdlt : 0 < δ) (hδ : δ^3+δ=4)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    K δ*D2 a b*D2 c d ≤ D3 (a*c) (a*d+b*c) (b*d) := by
  by_cases h : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d
  · obtain ⟨ha',hb',hc',hd'⟩ := h
    let s := b/a
    let t := d/c
    have hb'': b=a*s := by dsimp [s]; field_simp [ha'.ne']
    have hd'': d=c*t := by dsimp [t]; field_simp [hc'.ne']
    have hh := normalized_bound δ s t hdlt hδ (div_pos hb' ha') (div_pos hd' hc')
    have hs := mul_le_mul_of_nonneg_left hh (show 0 ≤ (a*c)^4 by positivity)
    rw [hb'',hd'']
    simp only [D3, D2] at *
    convert hs using 1 <;> ring
  · push_neg at h
    by_cases ha' : 0 < a
    · by_cases hb' : 0 < b
      · by_cases hc' : 0 < c
        · have hd0 := le_antisymm (h ha' hb' hc') hd
          subst d
          simp [D2]
          apply D3_nonneg <;> positivity
        · have hc0 := le_antisymm (le_of_not_gt hc') hc
          subst c
          simp [D2]
          apply D3_nonneg <;> positivity
      · have hb0 := le_antisymm (le_of_not_gt hb') hb
        subst b
        simp [D2]
        apply D3_nonneg <;> positivity
    · have ha0 := le_antisymm (le_of_not_gt ha') ha
      subst a
      simp [D2]
      apply D3_nonneg <;> positivity

theorem extremizer_exists (δ : ℝ) (hd : 0 < δ) :
    ∃ s : ℝ, 1 < s ∧ s+1/s=2+δ := by
  let H : ℝ := 2+δ
  let f : ℝ → ℝ := fun s => s^2-H*s+1
  have hH : 1 < H := by dsimp [H]; linarith
  have hf : Continuous f := by unfold f; fun_prop
  have hleft : f 1 < 0 := by norm_num [f,H]; linarith
  have hright : f H = 1 := by unfold f; ring
  have hin : 0 ∈ Set.Icc (f 1) (f H) := ⟨hleft.le, by rw [hright]; norm_num⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hH.le hf.continuousOn hin
  have hstrict : 1 < s := lt_of_le_of_ne hs.1 (by intro h; rw [←h] at he; linarith)
  have hsp : 0 < s := by linarith
  refine ⟨s, hstrict, ?_⟩
  change s+1/s=H
  field_simp [hsp.ne']
  dsimp [f] at he
  linarith

theorem attained (δ : ℝ) (hd : 0 < δ) (hδ : δ^3+δ=4) :
    ∃ s : ℝ, 1 < s ∧ 0 < D2 1 s ∧
      D3 1 (s+s) (s*s) = K δ*D2 1 s*D2 1 s := by
  obtain ⟨s, hs, hH⟩ := extremizer_exists δ hd
  have hp : 0 < s := by linarith
  have hW : (s+s)/s=2 := by field_simp [hp.ne']; ring
  have he : s*s=s^2 := by ring
  have hD : 0 < D2 1 s := by
    unfold D2
    exact mul_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
  refine ⟨s,hs,hD,?_⟩
  rw [show K δ*D2 1 s*D2 1 s = K δ*(D2 1 s*D2 1 s) by ring,
      D2_reduction s s s hp.ne' he, he, D3_reduction s _ hp.ne', hH, hW, reduced_eq δ hd hδ]
  ring

def IsBound (k : ℝ) : Prop :=
  ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    k*D2 a b*D2 c d ≤ D3 (a*c) (a*d+b*c) (b*d)

/-- The best constant for the noncyclic two-input-coefficient inequality
is the unique real root of Müller's proposed cubic. -/
theorem sharp_constant :
    ∃ k : ℝ, cubic k=0 ∧ (∀ x : ℝ, cubic x=0 → x=k) ∧
      0 < k ∧ IsBound k ∧ (∀ c : ℝ, IsBound c → c ≤ k) := by
  obtain ⟨δ, hδlo, _, hδ⟩ := delta_exists
  have hd : 0 < δ := by linarith
  have hk := K_cubic δ hd hδ
  refine ⟨K δ, hk, fun x hx => cubic_root_unique hx hk, ?_, ?_, ?_⟩
  · have h : 2/δ ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
    have h' : 0 ≤ 4/δ^2 := by positivity
    unfold K
    linarith
  · intro a b c d ha hb hc hd'
    exact noncyclic_bound δ a b c d hd hδ ha hb hc hd'
  · intro c hc
    obtain ⟨s, hs, hp, he⟩ := attained δ hd hδ
    have h := hc 1 s 1 s (by norm_num) (by linarith) (by norm_num) (by linarith)
    rw [show (1:ℝ)*1=1 by norm_num, show (1:ℝ)*s+s*1=s+s by ring, he] at h
    exact (mul_le_mul_iff_of_pos_right hp).mp ((mul_le_mul_iff_of_pos_right hp).mp h)

#print axioms sharp_constant
#print axioms attained
end SharpNoncyclic
