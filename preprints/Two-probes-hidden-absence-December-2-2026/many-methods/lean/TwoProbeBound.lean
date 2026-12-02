import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HiddenAtom
noncomputable section
set_option linter.unusedSectionVars false

def qd (a b c x : ℝ) : ℝ := a*x^2+b*x+c

theorem qd_upper (a b c u v x M : ℝ) (h : 0≤a) (l : u≤x) (r : x≤v)
    (hl : qd a b c u≤M) (hr : qd a b c v≤M) : qd a b c x≤M := by
  by_cases he : u=v
  · have eq : x=u := by linarith
    simpa [eq] using hl
  have hs : (v-u)*(qd a b c x-M) =
    (v-x)*(qd a b c u-M)+(x-u)*(qd a b c v-M)-a*(v-u)*(x-u)*(v-x) := by unfold qd; ring
  have hp : 0 < v-u := by
    have hh : u < v := lt_of_le_of_ne (le_trans l r) he
    linarith
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr r) (sub_nonpos.mpr hl)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l) (sub_nonpos.mpr hr)
  have h₃ := mul_nonneg (mul_nonneg (mul_nonneg h hp.le) (sub_nonneg.mpr l)) (sub_nonneg.mpr r)
  by_contra! hn
  have hh := mul_pos hp (sub_pos.mpr hn)
  linarith

theorem qd_lower (a b c u v x M : ℝ) (h : a≤0) (l : u≤x) (r : x≤v)
    (hl : M≤qd a b c u) (hr : M≤qd a b c v) : M≤qd a b c x := by
  have ng (y : ℝ) : qd (-a) (-b) (-c) y = -qd a b c y := by unfold qd; ring
  have hh := qd_upper (-a) (-b) (-c) u v x (-M) (by linarith) l r
    (by rw [ng]; linarith) (by rw [ng]; linarith)
  rw [ng] at hh
  linarith

def nHigh (e x y : ℝ) : ℝ :=
  e^2*(3-e)+2*e*(e-2)*(x+y)+2*(1-e)*(x^2+y^2)-2*(3*e^2-6*e+2)*x*y

def aHigh (e : ℝ) : ℝ := e^2*(1-e)
def dHigh (e : ℝ) : ℝ := e^2*(3-e)

theorem high_symm (e x y : ℝ) : nHigh e x y=nHigh e y x := by unfold nHigh; ring

theorem high_upper (e x y : ℝ) (he : 2/3≤e) (he' : e≤1)
    (hx : 0≤x) (hx' : x≤1) (hy : e≤y) (hy' : y≤1) :
    nHigh e x y≤aHigh e := by
  have v00 : nHigh e 0 e = aHigh e := by unfold nHigh aHigh; ring
  have v11 : nHigh e 1 1 = aHigh e := by unfold nHigh aHigh; ring
  have v01 : nHigh e 0 1 - aHigh e = -2*(1-e)*(2*e-1) := by unfold nHigh aHigh; ring
  have v10 : nHigh e 1 e - aHigh e = -2*(1-e)^2*(3*e-1) := by unfold nHigh aHigh; ring
  have h01 : nHigh e 0 1≤aHigh e := by
    have n := mul_nonneg (sub_nonneg.mpr he') (show 0≤2*e-1 by linarith)
    linarith
  have h10 : nHigh e 1 e≤aHigh e := by
    have n := mul_nonneg (sq_nonneg (1-e)) (show 0≤3*e-1 by linarith)
    linarith
  have form (x y : ℝ) :
      nHigh e x y=qd (2*(1-e)) (2*e*(e-2)-2*(3*e^2-6*e+2)*y)
        (e^2*(3-e)+2*e*(e-2)*y+2*(1-e)*y^2) x := by unfold nHigh qd; ring
  have r0 : nHigh e 0 y≤aHigh e := by
    rw [high_symm,form]
    apply qd_upper _ _ _ e 1 y _ (by linarith) hy hy'
    · rw [←form,high_symm,v00]
    · rw [←form,high_symm]; exact h01
  have r1 : nHigh e 1 y≤aHigh e := by
    rw [high_symm,form]
    apply qd_upper _ _ _ e 1 y _ (by linarith) hy hy'
    · rw [←form,high_symm]; exact h10
    · rw [←form,v11]
  rw [form]
  apply qd_upper _ _ _ 0 1 x _ (by linarith) hx hx'
  · rw [←form]; exact r0
  · rw [←form]; exact r1

theorem high_lower_edges (e : ℝ) (he : 2/3≤e) (he' : e≤1) :
    (∀ x : ℝ, 0≤x → -aHigh e≤nHigh e x e) ∧
    (∀ x : ℝ, -aHigh e≤nHigh e x 1) ∧
    (∀ y : ℝ, e≤y → y≤1 → -aHigh e≤nHigh e 0 y) := by
  have hδ : 0≤1-e := by linarith
  constructor
  · intro x hx
    have h : nHigh e x e+aHigh e =2*(1-e)*((x-e)^2+e*(3*e-2)*x) := by unfold nHigh aHigh; ring
    have nn := mul_nonneg (show 0≤2*(1-e) by linarith)
      (add_nonneg (sq_nonneg (x-e)) (mul_nonneg (mul_nonneg (show 0≤e by linarith)
        (show 0≤3*e-2 by linarith)) hx))
    linarith
  constructor
  · intro x
    have h : nHigh e x 1+aHigh e =2*(1-e)*(x-(1-e))^2 := by unfold nHigh aHigh; ring
    have hh := mul_nonneg (show 0≤2*(1-e) by linarith) (sq_nonneg (x-(1-e)))
    linarith
  · intro y hy hy'
    have eq : nHigh e 0 y-nHigh e 0 1=(1-y)*(2*e*(2-e)-2*(1-e)*(y+1)) := by
      unfold nHigh; ring
    have ge : 0≤2*e*(2-e)-2*(1-e)*(y+1) := by
      have h₁ := mul_le_mul_of_nonneg_left (show y+1≤2 by linarith) (show 0≤2*(1-e) by linarith)
      have h₂ := mul_nonneg (show 0≤e-2/3 by linarith) (show 0≤(10/3:ℝ)-e by linarith)
      nlinarith
    have hh := mul_nonneg (show 0≤1-y by linarith) ge
    have at1 : nHigh e 0 1+aHigh e =2*(1-e)^3 := by unfold nHigh aHigh; ring
    have cube : 0≤2*(1-e)^3 := by positivity
    linarith

theorem high_lower (e x y : ℝ) (he : 2/3≤e) (he' : e≤1)
    (hx : 0≤x) (hx' : x≤1) (hy : e≤y) (hy' : y≤1) :
    -aHigh e≤nHigh e x y := by
  obtain ⟨atE,at1,at0⟩ := high_lower_edges e he he'
  let s := x+y
  let lo := max 0 (s-1)
  let hi := min 1 (s-e)
  have low : lo≤x := max_le hx (by dsimp [s]; linarith)
  have high : x≤hi := le_min hx' (by dsimp [s]; linarith)
  have form (t : ℝ) : nHigh e t (s-t) =
      qd (2*(e-2)*(3*e-2)) (-(2*(e-2)*(3*e-2))*s)
        (e^2*(3-e)+2*e*(e-2)*s+2*(1-e)*s^2) t := by unfold nHigh qd; ring
  have K : 2*(e-2)*(3*e-2)≤0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have l : -aHigh e≤nHigh e lo (s-lo) := by
    dsimp only [lo]
    by_cases hs : s≤1
    · rw [max_eq_left (by linarith),sub_zero]
      exact at0 s (by dsimp [s]; linarith) hs
    · rw [max_eq_right (by linarith),show s-(s-1)=1 by ring]
      exact at1 _
  have h : -aHigh e≤nHigh e hi (s-hi) := by
    dsimp only [hi]
    by_cases hs : s-e≤1
    · rw [min_eq_right hs,show s-(s-e)=e by ring]
      exact atE _ (by dsimp [s]; linarith)
    · rw [min_eq_left (by linarith),high_symm]
      exact at1 _
  have hh := qd_lower _ _ _ lo hi x (-aHigh e) K low high
    (by rw [←form]; exact l) (by rw [←form]; exact h)
  rw [←form,show s-x=y by dsimp [s]; ring] at hh
  exact hh

theorem high_bound (e x y : ℝ) (he : 2/3≤e) (he' : e≤1)
    (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1) (gap : e≤x ∨ e≤y) :
    |nHigh e x y|≤aHigh e := by
  rcases gap with h|h
  · rw [high_symm,abs_le]
    exact ⟨high_lower e y x he he' hy hy' h hx',high_upper e y x he he' hy hy' h hx'⟩
  · rw [abs_le]
    exact ⟨high_lower e x y he he' hx hx' h hy',high_upper e x y he he' hx hx' h hy'⟩

def nLow (e x y : ℝ) : ℝ := 2*(2*(x+y)-2-e)^2-(2-e)^2
def aLow (e : ℝ) : ℝ := (2-e)^2
def dLow (e : ℝ) : ℝ := 2*(2+e)^2-(2-e)^2

theorem low_bound (e x y : ℝ) (he : 0≤e) (he' : e≤1)
    (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1) (gap : e≤x ∨ e≤y) :
    |nLow e x y|≤aLow e := by
  have leS : e≤x+y := by cases gap <;> linarith
  have h₁ : -(2-e)≤2*(x+y)-2-e := by linarith
  have h₂ : 2*(x+y)-2-e≤2-e := by linarith
  have h₃ := mul_nonneg (show 0≤(2-e)-(2*(x+y)-2-e) by linarith)
    (show 0≤(2-e)+(2*(x+y)-2-e) by linarith)
  rw [abs_le]
  unfold nLow aLow
  constructor
  · nlinarith [sq_nonneg (2*(x+y)-2-e)]
  · nlinarith

#print axioms high_bound
#print axioms low_bound
end
end HiddenAtom
