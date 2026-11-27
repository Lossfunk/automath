import Core
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

open Set
namespace MatrixSign
noncomputable section

def spread (l u : ℝ) : ℝ := (u-l)/(u+l)

theorem spread_nonneg {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    0 ≤ spread l u := div_nonneg (sub_nonneg.mpr hlu) (by linarith)

theorem spread_le_one {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    spread l u ≤ 1 := by
  apply (div_le_iff₀ (show 0 < u+l by linarith)).2
  linarith

theorem cubic_interval_spread (a b l u L U : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (hL : 0 < L) (hLU : L ≤ U)
    (h : ∀ x ∈ Icc l u, cubic a b x ∈ Icc L U) :
    (spread l u)^2 / 4 ≤ spread L U := by
  by_cases heq : l = u
  · simp [spread, heq]
    exact spread_nonneg hL hLU
  let s := spread l u
  let mid := (u+l)/2
  let M := (U+L)/2
  have hM : 0 < M := by dsimp [M]; linarith
  have hden : 0 < u+l := by linarith
  have hs : 0 < s := div_pos (sub_pos.mpr (lt_of_le_of_ne hlu heq)) hden
  have ha (v : ℝ) : cubic (a*mid/M) (b*mid^3/M) v = cubic a b (mid*v)/M := by
    unfold cubic
    ring
  have hl' : mid*(1-s) = l := by
    dsimp [mid,s,spread]
    field_simp <;> ring
  have hu' : mid*(1+s) = u := by
    dsimp [mid,s,spread]
    field_simp <;> ring
  have hmid : mid ∈ Icc l u := by
    constructor <;> dsimp [mid] <;> linarith
  have hnormalize (v : ℝ) (hv : mid*v ∈ Icc l u) :
      |cubic (a*mid/M) (b*mid^3/M) v - 1| ≤ spread L U := by
    have hh := h _ hv
    rw [ha, abs_le]
    constructor
    · unfold spread
      have h1 : -( (U-L)/(U+L)) = L/M-1 := by
        dsimp [M]
        have hD : U+L ≠ 0 := by linarith
        field_simp <;> ring
      rw [h1]
      exact sub_le_sub_right (div_le_div_of_nonneg_right hh.1 hM.le) _
    · unfold spread
      have h1 : (U-L)/(U+L) = U/M-1 := by
        dsimp [M]
        have hD : U+L ≠ 0 := by linarith
        field_simp <;> ring
      rw [h1]
      exact sub_le_sub_right (div_le_div_of_nonneg_right hh.2 hM.le) _
  have H := cubic_three_point (a*mid/M) (b*mid^3/M) s (spread L U)
    hs (spread_le_one hl hlu) (hnormalize 1 (by simpa using hmid))
      (hnormalize (1+s) (by rw [hu']; exact ⟨hlu,le_rfl⟩))
      (hnormalize (1-s) (by rw [hl']; exact ⟨le_rfl,hlu⟩))
  exact (div_le_iff₀ (by norm_num)).2 (by linarith)

def cubicRun : List (ℝ × ℝ) → ℝ → ℝ
  | [], x => x
  | (a,b) :: cs, x => cubicRun cs (cubic a b x)

lemma cubicRun_zero (cs : List (ℝ × ℝ)) : cubicRun cs 0 = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨a,b⟩
    simpa [cubicRun,cubic] using ih

lemma cubicRun_neg (cs : List (ℝ × ℝ)) (x : ℝ) :
    cubicRun cs (-x) = -cubicRun cs x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨a,b⟩
    simp only [cubicRun]
    have : cubic a b (-x) = -cubic a b x := by unfold cubic; ring
    rw [this, ih]

lemma cubic_continuous (a b : ℝ) : Continuous (cubic a b) :=
  (continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.pow 3))

lemma abs_cubic_image (a b l u : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (h : ∀ x ∈ Icc l u, cubic a b x ≠ 0) :
    ∃ L U : ℝ, 0 < L ∧ L ≤ U ∧
      (fun x => |cubic a b x|) '' Icc l u = Icc L U ∧
      (spread l u)^2 / 4 ≤ spread L U := by
  let f := cubic a b
  let g : ℝ → ℝ := fun x => |f x|
  have hc : Continuous f := cubic_continuous a b
  have hg : Continuous g := hc.abs
  let p := sInf (f '' Icc l u)
  let q := sSup (f '' Icc l u)
  let L := sInf (g '' Icc l u)
  let U := sSup (g '' Icc l u)
  have himg : f '' Icc l u = Icc p q := hc.continuousOn.image_Icc hlu
  have himg' : g '' Icc l u = Icc L U := hg.continuousOn.image_Icc hlu
  have hLU : L ≤ U := by
    have hmem : g l ∈ Icc L U := himg' ▸ mem_image_of_mem g (left_mem_Icc.mpr hlu)
    exact hmem.1.trans hmem.2
  have hL : 0 < L := by
    have hm : L ∈ g '' Icc l u := himg'.symm ▸ left_mem_Icc.mpr hLU
    obtain ⟨z,hz,hz'⟩ := hm
    rw [← hz']
    exact abs_pos.mpr (h z hz)
  refine ⟨L,U,hL,hLU,himg',?_⟩
  have hn : (0:ℝ) ∉ Icc p q := by
    intro hz
    have hh : (0:ℝ) ∈ f '' Icc l u := himg.symm ▸ hz
    obtain ⟨z,hz,hz'⟩ := hh
    exact h z hz hz'
  have habs (x : ℝ) (hx : x ∈ Icc l u) : g x ∈ Icc L U := by
    rw [← himg']
    exact mem_image_of_mem _ hx
  by_cases hp : 0 < p
  · apply cubic_interval_spread a b l u L U hl hlu hL hLU
    intro x hx
    have hm : f x ∈ Icc p q := himg ▸ mem_image_of_mem f hx
    have hh := habs x hx
    simpa [g,abs_of_pos (hp.trans_le hm.1)] using hh
  · have hq : q < 0 := by
      exact lt_of_not_ge (fun hq => hn ⟨le_of_not_gt hp,hq⟩)
    apply cubic_interval_spread (-a) (-b) l u L U hl hlu hL hLU
    intro x hx
    have hm : f x ∈ Icc p q := himg ▸ mem_image_of_mem f hx
    have hh := habs x hx
    have he : cubic (-a) (-b) x = -f x := by dsimp [f,cubic]; ring
    rw [he]
    simpa [g,abs_of_neg (hm.2.trans_lt hq)] using hh

theorem cubic_run_lower (cs : List (ℝ × ℝ)) {l u e : ℝ}
    (hl : 0 < l) (hlu : l ≤ u)
    (h : ∀ x ∈ Icc l u, abs (abs (cubicRun cs x)-1) ≤ e) :
    4 * (spread l u / 4)^(2^cs.length) ≤ e := by
  induction cs generalizing l u with
  | nil =>
    simp only [List.length_nil,pow_zero,pow_one]
    have hL := abs_le.mp (h l (left_mem_Icc.mpr hlu))
    have hU := abs_le.mp (h u (right_mem_Icc.mpr hlu))
    simp only [cubicRun,abs_of_pos hl,abs_of_pos (hl.trans_le hlu)] at hL hU
    have hh : spread l u ≤ e := by
      apply (div_le_iff₀ (show 0 < u+l by linarith)).2
      have h1 := mul_le_mul_of_nonneg_right (show u ≤ 1+e by linarith [hU.2]) hl.le
      have h2 := mul_le_mul_of_nonneg_right (show 1-e ≤ l by linarith [hL.1]) (hl.trans_le hlu).le
      nlinarith only [h1,h2]
    linarith
  | cons c cs ih =>
    rcases c with ⟨a,b⟩
    by_cases he : 1 ≤ e
    · apply le_trans _ he
      have h0 : 0 ≤ spread l u / 4 := by have := spread_nonneg hl hlu; positivity
      have h1 : spread l u / 4 ≤ 1 := by linarith [spread_le_one hl hlu]
      have hN : (2^((a,b)::cs).length : ℕ) ≠ 0 := by positivity
      have hh := pow_le_pow_of_le_one h0 h1 (Nat.one_le_iff_ne_zero.mpr hN)
      linarith [spread_le_one hl hlu]
    have hnon (x : ℝ) (hx : x ∈ Icc l u) : cubic a b x ≠ 0 := by
      intro hzero
      have hh := h x hx
      simp [cubicRun,hzero,cubicRun_zero] at hh
      exact he hh
    obtain ⟨L,U,hL,hLU,himg,hspread⟩ := abs_cubic_image a b l u hl hlu hnon
    have htail (y : ℝ) (hy : y ∈ Icc L U) : abs (abs (cubicRun cs y)-1) ≤ e := by
      rw [← himg] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      have hh := h x hx
      change abs (abs (cubicRun cs (cubic a b x))-1) ≤ e at hh
      by_cases hx' : 0 ≤ cubic a b x
      · simpa [abs_of_nonneg hx'] using hh
      · simpa [abs_of_neg (lt_of_not_ge hx'), cubicRun_neg, abs_neg] using hh
    apply le_trans _ (ih hL hLU htail)
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm (2^cs.length) 2,pow_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by have := spread_nonneg hl hlu; positivity)
    nlinarith only [hspread]

#print axioms cubic_interval_spread
#print axioms cubic_run_lower
end
end MatrixSign
