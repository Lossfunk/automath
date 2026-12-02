import MethodCorners
import MethodParity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp

namespace HiddenAtom.Many.High
noncomputable section

def poly (H e x : ℝ) : ℝ := (2*H-1)*x^2-(2*H-e)*x+(1-e)*H^2
def G (K e s : ℝ) : ℝ := (e*(K-1)*s+(1-e)*s^2)/(K-e)
def gap (K e s : ℝ) : ℝ := (s-e)*(K-s)
def width (K e s : ℝ) : ℝ := gap K e s/(e*K+gap K e s)

theorem root_exists (H e : ℝ) (hh : 1≤H) (he : 0<e) (he1 : e≤1)
    (hf : 2*H/(2*H+1) ≤ e) :
    ∃ x ∈ Set.Icc 0 (e/2), poly H e x = 0 := by
  have hd : 0 < 2*H+1 := by linarith
  have hf' := (div_le_iff₀ hd).mp hf
  have hfactor : poly H e (e/2) = (e-2*H)*(e*(2*H+1)-2*H)/4 := by unfold poly; ring
  have hf0 : poly H e (e/2) ≤ 0 := by
    rw [hfactor]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by norm_num)
  have h0f : 0 ≤ poly H e 0 := by
    simpa [poly] using mul_nonneg (sub_nonneg.mpr he1) (sq_nonneg H)
  have hc : Continuous (poly H e) := by unfold poly; fun_prop
  exact intermediate_value_Icc' (by positivity : (0:ℝ)≤e/2) hc.continuousOn ⟨hf0,h0f⟩

theorem root_sq (H e x : ℝ) (hh : 1≤H) (he1 : e≤1) (hr : poly H e x=0) :
    H+x^2=G (2*H) e (H+x) := by
  unfold G
  apply (eq_div_iff (by linarith : 2*H-e≠0)).mpr
  unfold poly at hr
  linear_combination (norm := ring_nf) hr

def slope (K e x : ℝ) : ℝ :=
  (e-2*x)*(K-e)/(K-e-2*(K-1)*x)
def ccoef (K e l : ℝ) := 1+l*(1-e)/(K-e)
def acoef (K e l : ℝ) := -(K+e)+l*(e*(K-1))/(K-e)
def score (K e l s q : ℝ) := (s-e)*(s-K)-l*(q-G K e s)

theorem denominator_pos (H e x : ℝ) (hh : 1≤H) (he1 : e≤1)
    (hx : x≤e/2) (hr : poly H e x=0) :
    0<2*H-e-2*(2*H-1)*x := by
  have hsplit : 2*H-e-2*(2*H-1)*x = 2*H*(1-e)+(2*H-1)*(e-2*x) := by ring
  rw [hsplit]
  have hp : 0<2*H := by linarith
  have hp' : 0<2*H-1 := by linarith
  rcases lt_or_eq_of_le he1 with hl|rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos hp (by linarith)) (mul_nonneg hp'.le (by linarith))
  · have hl : x<1/2 := by
      by_contra! hn
      have hxe : x=1/2 := by linarith
      rw [hxe] at hr
      unfold poly at hr
      nlinarith
    norm_num
    exact mul_pos hp' (by linarith)

theorem slope_bounds (H e x : ℝ) (hh : 1≤H) (he : 0<e) (he1 : e≤1)
    (hx0 : 0≤x) (hx : x≤e/2) (hr : poly H e x=0) :
    0≤slope (2*H) e x ∧ slope (2*H) e x≤1 := by
  have hd := denominator_pos H e x hh he1 hx hr
  unfold slope
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le,?_⟩
  apply (div_le_iff₀ hd).mpr
  have hnn := mul_nonneg (show 0≤1-e by linarith) (show 0≤2*H-e+2*x by linarith)
  nlinarith

theorem score_expand (K e l s q : ℝ) (h : K-e≠0) :
    score K e l s q=ccoef K e l*s^2+acoef K e l*s+e*K-l*q := by
  unfold score G ccoef acoef
  field_simp [h]
  <;> ring

theorem stationary (H e x : ℝ) (hh : 1≤H) (he1 : e≤1)
    (hx : x≤e/2) (hr : poly H e x=0) :
    acoef (2*H) e (slope (2*H) e x) =
      -2*ccoef (2*H) e (slope (2*H) e x)*(H+x)+2*slope (2*H) e x*x := by
  have hd := (denominator_pos H e x hh he1 hx hr).ne'
  have hde : 2*H-e≠0 := by linarith
  unfold slope acoef ccoef
  field_simp [hd,hde]
  <;> ring

#print axioms root_exists
#print axioms slope_bounds
#print axioms stationary
end
end HiddenAtom.Many.High
