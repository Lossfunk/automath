import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MatrixSign
noncomputable section

def cubic (a b x : ℝ) : ℝ := a*x + b*x^3

theorem cubic_three_point (a b s e : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (h0 : |cubic a b 1 - 1| ≤ e)
    (hp : |cubic a b (1+s) - 1| ≤ e)
    (hm : |cubic a b (1-s) - 1| ≤ e) :
    s^2 ≤ 4*e := by
  let p0 := cubic a b 1
  let pp := cubic a b (1+s)
  let pm := cubic a b (1-s)
  change |p0 - 1| ≤ e at h0
  change |pp - 1| ≤ e at hp
  change |pm - 1| ≤ e at hm
  obtain ⟨h01,h02⟩ := abs_le.mp h0
  obtain ⟨hp1,hp2⟩ := abs_le.mp hp
  obtain ⟨hm1,hm2⟩ := abs_le.mp hm
  have he : 0 ≤ e := le_trans (abs_nonneg _) h0
  have hsq : s^2 ≤ 1 := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hid : 6*s^2*p0 = 3*s*(pp-pm) - (2+s^2)*(pp+pm-2*p0) := by
    dsimp [p0, pp, pm, cubic]
    ring
  have hA := mul_le_mul_of_nonneg_left (show 1-e ≤ p0 by linarith) (show 0 ≤ 6*s^2 by positivity)
  have hB := mul_le_mul_of_nonneg_left (show pp-pm ≤ 2*e by linarith) (show 0 ≤ 3*s by positivity)
  have hC := mul_le_mul_of_nonneg_left (show -(pp+pm-2*p0) ≤ 4*e by linarith) (show 0 ≤ 2+s^2 by positivity)
  have hD := mul_le_mul_of_nonneg_right hs1 he
  have hE := mul_le_mul_of_nonneg_right hsq he
  nlinarith only [hid,hA,hB,hC,hD,hE]

def padeQ (y : ℝ) : ℝ :=
  1 + y/2 + 3*y^2/8 + 5*y^3/16 + 35*y^4/128 + 63*y^5/256 +
  231*y^6/1024 + 429*y^7/2048 + 6435*y^8/32768

def padeR (y : ℝ) : ℝ :=
  (398295040 + 179232768*y + 122204160*y^2 + 93350400*y^3 +
    75398400*y^4 + 63011520*y^5 + 53909856*y^6 +
    46930455*y^7 + 41409225*y^8) / 1073741824

theorem pade_residual_identity (y : ℝ) :
    1 - (1-y)*(padeQ y)^2 = y^9 * padeR y := by
  unfold padeQ padeR
  ring

lemma padeQ_nonneg (y : ℝ) (hy : 0 ≤ y) : 0 ≤ padeQ y := by
  unfold padeQ
  positivity

lemma padeR_range (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ padeR y ∧ padeR y ≤ 1 := by
  unfold padeR
  constructor
  · positivity
  · have h (n : ℕ) : y^n ≤ 1 := pow_le_one₀ hy hy1
    linarith [h 2, h 3, h 4, h 5, h 6, h 7, h 8]

def pade (x : ℝ) : ℝ := x * padeQ (1-x^2)

theorem pade_step (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ pade x ∧ pade x ≤ 1 ∧ 1 - (pade x)^2 ≤ (1-x^2)^9 := by
  let y := 1-x^2
  have hy : 0 ≤ y := by
    dsimp [y]; nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have hy1 : y ≤ 1 := by dsimp [y]; nlinarith [sq_nonneg x]
  obtain ⟨hr,hr1⟩ := padeR_range y hy hy1
  have hnon : 0 ≤ pade x := mul_nonneg hx (padeQ_nonneg y hy)
  have hid : 1-(pade x)^2 = y^9 * padeR y := by
    calc
      1-(pade x)^2 = 1-(1-y)*(padeQ y)^2 := by unfold pade; dsimp [y]; ring
      _ = _ := pade_residual_identity y
  have hu : pade x ≤ 1 := by
    have := mul_nonneg (pow_nonneg hy 9) hr
    nlinarith [mul_nonneg hnon (show 0 ≤ 1 + pade x by linarith)]
  refine ⟨hnon,hu,?_⟩
  rw [hid]
  simpa using mul_le_mul_of_nonneg_left hr1 (pow_nonneg hy 9)

theorem pade_iterate (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ pade^[n] x ∧ pade^[n] x ≤ 1 ∧
      1-(pade^[n] x)^2 ≤ (1-x^2)^(9^n) := by
  induction n with
  | zero => simp [hx,hx1]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hpos,h1,herr⟩ := ih
    obtain ⟨hnon,hu,hstep⟩ := pade_step (pade^[n] x) hpos h1
    refine ⟨hnon,hu,hstep.trans ?_⟩
    have hn : 0 ≤ 1-(pade^[n] x)^2 := by
      nlinarith [mul_nonneg hpos (sub_nonneg.mpr h1)]
    calc
      _ ≤ ((1-x^2)^(9^n))^9 := pow_le_pow_left₀ hn herr 9
      _ = _ := by rw [← pow_mul, ← pow_succ]

/-- Any monic degree-eight polynomial admits this three-product evaluation. -/
theorem three_product_eval (a0 a1 a2 a3 a4 a5 a6 a7 y : ℝ) :
    let u3 := a7/2
    let u2 := (a6-u3^2)/2
    let u1 := (a5-2*u3*u2)/2
    let u0 := (a4+1-2*u3*u1-u2^2)/2
    let v1 := (2*u3*u0+2*u2*u1-a3)/2
    let z := y*y
    let w := z*(z+u3*y)
    let U := w+u2*z+u1*y+u0
    let V := z+v1*y
    let W := (U+V)*(U-V)
    a0+a1*y+a2*y^2+a3*y^3+a4*y^4+a5*y^5+a6*y^6+a7*y^7+y^8 =
      W+(a0-u0^2)+(a1-2*u0*u1)*y+(a2-u1^2-2*u0*u2+v1^2)*z := by
  dsimp
  ring

#print axioms cubic_three_point
#print axioms pade_residual_identity
#print axioms pade_iterate
#print axioms three_product_eval
end
end MatrixSign
