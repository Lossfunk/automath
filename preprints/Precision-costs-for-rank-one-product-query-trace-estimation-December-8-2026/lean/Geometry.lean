import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace NoisyProduct

abbrev Plane := ℝ × ℝ

def ip (x y : Plane) : ℝ := x.1*y.1+x.2*y.2
def wedge (x y : Plane) : ℝ := x.1*y.2-x.2*y.1
def Unit (x : Plane) : Prop := ip x x = 1

noncomputable def chart (t : ℝ) : Plane := ((1-t^2)/(1+t^2),2*t/(1+t^2))

theorem unit_chart (t : ℝ) : Unit (chart t) := by
  have h : 0 < 1+t^2 := by positivity
  unfold Unit ip chart
  dsimp
  field_simp
  ring

theorem ip_wedge (x y : Plane) (hx : Unit x) (hy : Unit y) :
    ip x y ^ 2 + wedge x y ^ 2 = 1 := by
  have h : ip x y ^ 2 + wedge x y ^ 2 = ip x x * ip y y := by unfold ip wedge; ring
  rw [h,hx,hy,mul_one]

theorem wedge_chart (t s : ℝ) :
    wedge (chart t) (chart s) =
      2*(s-t)*(1+s*t) / ((1+t^2)*(1+s^2)) := by
  have ht : 0 < 1+t^2 := by positivity
  have hs : 0 < 1+s^2 := by positivity
  unfold wedge chart
  dsimp
  field_simp
  ring

theorem wedge_chart_abs (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |wedge (chart t) (chart s)| * ((1+t^2)*(1+s^2)) =
      2 * |s-t| * (1+s*t) := by
  have hden : 0 < (1+t^2)*(1+s^2) := by positivity
  rw [wedge_chart, abs_div, abs_of_pos hden, div_mul_cancel₀ _ hden.ne',
    abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ)≤2 by norm_num),
    abs_of_nonneg (show 0≤1+s*t by positivity)]

theorem chart_two_sided (t s : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    |s-t| ≤ 2*|wedge (chart t) (chart s)| ∧
      |wedge (chart t) (chart s)| ≤ 2*|s-t| := by
  have h := wedge_chart_abs t s ht hs
  have ht2 : t^2≤1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hs2 : s^2≤1 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs1)]
  have hden : (1+t^2)*(1+s^2) ≤ 4 := by
    calc
      _ ≤ (2:ℝ)*2 := mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hpos := mul_nonneg hs ht
  have hden' : 1+s*t ≤ (1+t^2)*(1+s^2) := by
    nlinarith [sq_nonneg (s-t), mul_nonneg (sq_nonneg s) (sq_nonneg t)]
  constructor
  · have a := mul_le_mul_of_nonneg_left hden (abs_nonneg (wedge (chart t) (chart s)))
    have b := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (abs_nonneg (s-t))) hpos
    nlinarith
  · by_contra hn
    have hden0 : 0 < (1+t^2)*(1+s^2) := by positivity
    have a := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hden0
    have b := mul_le_mul_of_nonneg_left hden' (show 0≤2*|s-t| by positivity)
    nlinarith

noncomputable def defect (x : Plane) (t : ℝ) : ℝ := wedge (chart t) x ^ 2

theorem defect_le_one (x : Plane) (hx : Unit x) (t : ℝ) : defect x t ≤ 1 := by
  have h := ip_wedge (chart t) x (unit_chart t) hx
  unfold defect
  nlinarith [sq_nonneg (ip (chart t) x)]

theorem wedge_projection (x u v : Plane) (hx : Unit x) (hu : Unit u) (hv : Unit v) :
    wedge u v ^ 2 ≤ 2*(wedge u x ^ 2 + wedge v x ^ 2) := by
  have ha := ip_wedge u x hu hx
  have hb := ip_wedge v x hv hx
  have h : wedge u v = ip u x * wedge x v + wedge u x * ip v x := by
    calc
      _ = wedge u v * ip x x := by rw [hx,mul_one]
      _ = _ := by unfold wedge ip; ring
  have hd : wedge x v = -(wedge v x) := by unfold wedge; ring
  let a := ip u x * wedge x v
  let b := wedge u x * ip v x
  have h1 : a^2 ≤ wedge v x ^ 2 := by
    unfold a
    rw [hd,mul_pow,neg_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [sq_nonneg (wedge u x)])
  have h2 : b^2 ≤ wedge u x ^ 2 := by
    unfold b
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_nonneg (wedge v x)])
  change wedge u v = a+b at h
  rw [h]
  nlinarith [sq_nonneg (a-b)]

theorem closest_controls_distance (x : Plane) (hx : Unit x) (t s : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hmin : defect x s ≤ defect x t) : (s-t)^2 ≤ 16*defect x t := by
  have h1 := (chart_two_sided t s ht ht1 hs hs1).1
  have h2 := wedge_projection x (chart t) (chart s) hx (unit_chart t) (unit_chart s)
  have he := mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
  unfold defect at *
  nlinarith [sq_abs (s-t), sq_abs (wedge (chart t) (chart s))]

lemma one_add_sum_le_prod {J : Type*} (S : Finset J) (d : J → ℝ) (hd : ∀ i, 0 ≤ d i) :
    1+(∑ i ∈ S,d i) ≤ ∏ i ∈ S, (1+d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have a := mul_le_mul_of_nonneg_left ih (by have := hd i; positivity : 0≤1+d i)
    have b := Finset.sum_nonneg (fun j (_ : j ∈ S) => hd j)
    nlinarith [mul_nonneg (hd i) b]

lemma one_sub_sum_le_prod {J : Type*} (S : Finset J) (d : J → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) :
    1-(∑ i ∈ S,d i) ≤ ∏ i ∈ S, (1-d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have a := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hd1 i))
    have b := Finset.sum_nonneg (fun j (_ : j ∈ S) => hd j)
    nlinarith [mul_nonneg (hd i) b]

lemma mass_controls_defect {J : Type*} [Fintype J] (d : J → ℝ)
    (hd1 : ∀ i, d i ≤ 1) (g : ℝ) (hg : 0 < g)
    (h : g ≤ ∏ i, (1-d i)) : (∑ i,d i) ≤ -Real.log g := by
  have hp : 0 < ∏ i, (1-d i) := hg.trans_le h
  have hi (i : J) : 0 < 1-d i := by
    have hne : 1-d i ≠ 0 := fun hzero => hp.ne'
      (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
    exact lt_of_le_of_ne (sub_nonneg.mpr (hd1 i)) (Ne.symm hne)
  have hlog := Real.strictMonoOn_log.monotoneOn hg hp h
  rw [Real.log_prod _ _ (fun i _ => (hi i).ne')] at hlog
  have hsum : ∑ i, Real.log (1-d i) ≤ ∑ i, -d i := by
    apply Finset.sum_le_sum
    intro i _
    have hh := Real.log_le_sub_one_of_pos (hi i)
    linarith
  rw [Finset.sum_neg_distrib] at hsum
  linarith

end NoisyProduct
