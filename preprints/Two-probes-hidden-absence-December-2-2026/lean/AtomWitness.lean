import AtomicWidth
import TwoProbeBound
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

namespace HiddenAtom
noncomputable section
open scoped BigOperators

def admissible (e x y : ℝ) : Prop :=
  0≤x ∧ x≤1 ∧ 0≤y ∧ y≤1 ∧ ((x=0 ∧ y=0) ∨ e≤x ∨ e≤y)

def atom (x y : ℝ) : ℝ := by
  classical
  exact if x=0 ∧ y=0 then 1 else 0

def moment (x y : ℝ) : Fin 5 → ℝ := ![x,y,x^2,x*y,y^2]

def highTarget (e : ℝ) := (1-e)/(2-e)
def lowTarget (e : ℝ) := (2-e)^2/(2+e)^2

def hx (e : ℝ) : Fin 6 → ℝ := ![0,0,e,1,1-e,1]
def hy (e : ℝ) : Fin 6 → ℝ := ![0,e,0,1-e,1,1]
def hw (e : ℝ) : Fin 6 → ℝ := ![1-e,-(1/2),-(1/2),1/2,1/2,-(1-e)]

theorem high_admissible (e : ℝ) (he : 2/3≤e) (h1 : e≤1) (j : Fin 6) :
    admissible e (hx e j) (hy e j) := by
  have h0 : 0≤e := by linarith
  have d0 : 0≤1-e := by linarith
  have d1 : 1-e≤1 := by linarith
  fin_cases j <;> simp [admissible,hx,hy,h0,h1,d0,d1]

theorem high_total (e : ℝ) : (∑ j : Fin 6, hw e j)=0 := by
  simp [hw,Fin.sum_univ_succ] <;> ring

theorem high_mom (e : ℝ) (i : Fin 5) :
    expectation (hw e) (fun j => moment (hx e j) (hy e j) i)=0 := by
  fin_cases i <;> simp [expectation,hw,hx,hy,moment,Fin.sum_univ_succ] <;> ring

theorem high_norm (e : ℝ) (h1 : e≤1) : (∑ j : Fin 6, |hw e j|)=2*(2-e) := by
  simp [hw,Fin.sum_univ_succ,abs_of_nonneg (show 0≤1-e by linarith),
    abs_of_nonpos (show -1+e≤0 by linarith),abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  ring_nf
  rw [abs_of_nonpos (show -1+e≤0 by linarith),abs_of_nonneg (show (0:ℝ)≤1/2 by norm_num)]
  norm_num
  ring

theorem high_atom (e : ℝ) (he : 0<e) :
    expectation (hw e) (fun j => atom (hx e j) (hy e j))=1-e := by
  simp [expectation,hw,hx,hy,atom,he.ne',Fin.sum_univ_succ]

def midpoint (e : ℝ) := (2+e)/2
def lx (e : ℝ) : Fin 7 → ℝ := ![0,0,e,midpoint e/2,1,midpoint e-1,1]
def ly (e : ℝ) : Fin 7 → ℝ := ![0,e,0,midpoint e/2,midpoint e-1,1,1]
def lw (e : ℝ) : Fin 7 → ℝ :=
  ![(2-e)^4,-(e+2)*(2-e)^2,-(e+2)*(2-e)^2,16*e*(2-3*e),
    4*e^2*(e+2),4*e^2*(e+2),-e*(e+2)*(2-e)^2]

theorem low_admissible (e : ℝ) (he : 0<e) (h1 : e≤2/3) (j : Fin 7) :
    admissible e (lx e j) (ly e j) := by
  have h0 : 0≤e := he.le
  have m : e≤(2+e)/2/2 := by linarith
  have m0 : 0≤(2+e)/2/2 := by linarith
  have m1 : (2+e)/2/2≤1 := by linarith
  have n0 : 1≤(2+e)/2 := by linarith
  have n1 : (2+e)/2≤1+1 := by linarith
  have hE : e≤1 := by linarith
  fin_cases j <;> simp [admissible,lx,ly,midpoint,h0,m,m0,m1,n0,n1,hE]

theorem low_total (e : ℝ) : (∑ j : Fin 7, lw e j)=0 := by
  simp [lw,Fin.sum_univ_succ]
  ring

theorem low_mom (e : ℝ) (i : Fin 5) :
    expectation (lw e) (fun j => moment (lx e j) (ly e j) i)=0 := by
  fin_cases i <;> simp [expectation,lw,lx,ly,moment,midpoint,Fin.sum_univ_succ] <;> ring

theorem low_norm (e : ℝ) (he : 0<e) (h1 : e≤2/3) :
    (∑ j : Fin 7, |lw e j|)=2*(2+e)^2*(2-e)^2 := by
  have hA : 0≤(2-e)^4 := pow_nonneg (by linarith) _
  have hB : 0≤(e+2)*(2-e)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hC : 0≤16*e*(2-3*e) := mul_nonneg (by linarith) (by linarith)
  have hD : 0≤4*e^2*(e+2) := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  have hE : 0≤e*(e+2)*(2-e)^2 :=
    mul_nonneg (mul_nonneg he.le (by linarith)) (sq_nonneg _)
  simp [lw,Fin.sum_univ_succ,abs_of_nonneg hA,abs_of_nonpos (neg_nonpos.mpr hB),
    abs_of_nonneg hC,abs_of_nonneg hD,abs_of_nonpos (neg_nonpos.mpr hE),
    abs_neg,abs_mul,abs_of_nonneg (by linarith : 0≤e+2),abs_of_nonneg he.le,
    abs_of_nonpos (show -2-e≤0 by linarith)]
  ring_nf
  rw [abs_of_nonpos (show -2-e≤0 by linarith)]
  ring

theorem low_atom (e : ℝ) (he : 0<e) :
    expectation (lw e) (fun j => atom (lx e j) (ly e j))=(2-e)^4 := by
  have h : (2+e)/2/2≠0 := by linarith
  simp [expectation,lw,lx,ly,midpoint,atom,he.ne',h,Fin.sum_univ_succ]

theorem high_attained (e : ℝ) (he : 2/3≤e) (h1 : e≤1) :
    ∃ p q : Fin 6 → ℝ, prob p ∧ prob q ∧
      (∀ i, expectation p (fun j => moment (hx e j) (hy e j) i)=
        expectation q (fun j => moment (hx e j) (hy e j) i)) ∧
      expectation p (fun j => atom (hx e j) (hy e j))-
        expectation q (fun j => atom (hx e j) (hy e j))=highTarget e := by
  have hz : 0 < ∑ j : Fin 6, |hw e j| := by rw [high_norm e h1]; linarith
  obtain ⟨p,q,hp,hq,hm,hd⟩ := indistinguishable (hw e) (fun j => atom (hx e j) (hy e j))
    (fun i j => moment (hx e j) (hy e j) i) (high_total e) hz (high_mom e)
  refine ⟨p,q,hp,hq,hm,?_⟩
  rw [hd,high_atom e (by linarith),high_norm e h1]
  congr 1
  ring

theorem low_attained (e : ℝ) (he : 0<e) (h1 : e≤2/3) :
    ∃ p q : Fin 7 → ℝ, prob p ∧ prob q ∧
      (∀ i, expectation p (fun j => moment (lx e j) (ly e j) i)=
        expectation q (fun j => moment (lx e j) (ly e j) i)) ∧
      expectation p (fun j => atom (lx e j) (ly e j))-
        expectation q (fun j => atom (lx e j) (ly e j))=lowTarget e := by
  have h₂ : 0<2-e := by linarith
  have hz : 0 < ∑ j : Fin 7, |lw e j| := by rw [low_norm e he h1]; positivity
  obtain ⟨p,q,hp,hq,hm,hd⟩ := indistinguishable (lw e) (fun j => atom (lx e j) (ly e j))
    (fun i j => moment (lx e j) (ly e j) i) (low_total e) hz (low_mom e)
  refine ⟨p,q,hp,hq,hm,?_⟩
  rw [hd,low_atom e he,low_norm e he h1]
  unfold lowTarget
  field_simp [h₂.ne',show 2+e≠0 by linarith]
  ring

#print axioms high_attained
#print axioms low_attained
end
end HiddenAtom
