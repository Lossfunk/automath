import AtomWitness

namespace HiddenAtom
noncomputable section
open scoped BigOperators
open Finset

variable {J : Type*} [Fintype J]

def share (m x y : J→ℝ) := expectation m (fun j => atom (x j) (y j))
def sameMoments (m n x y : J→ℝ) :=
  ∀ i, expectation m (fun j => moment (x j) (y j) i) =
    expectation n (fun j => moment (x j) (y j) i)

def poly (a b c d : ℝ) (x y : ℝ) : ℝ :=
  a+b*(x+y)+c*(x^2+y^2)+d*x*y

theorem poly_moments (m x y : J→ℝ) (a b c d : ℝ) :
    expectation m (fun j => poly a b c d (x j) (y j)) =
      a*(∑ j : J, m j) +
      b*(expectation m x+expectation m y) +
      c*(expectation m (fun j => x j^2)+expectation m (fun j => y j^2)) +
      d*expectation m (fun j => x j*y j) := by
  unfold expectation
  calc
    _ = ∑ j : J, (a*m j+(b*(m j*x j)+b*(m j*y j))+
          (c*(m j*x j^2)+c*(m j*y j^2))+d*(m j*(x j*y j))) := by
      apply sum_congr rfl; intro j _; unfold poly; ring
    _ = _ := by simp only [sum_add_distrib,←mul_sum,mul_add]

theorem same_poly (m n x y : J→ℝ) (hm : prob m) (hn : prob n) (same : sameMoments m n x y)
    (a b c d : ℝ) :
    expectation m (fun j => poly a b c d (x j) (y j)) =
      expectation n (fun j => poly a b c d (x j) (y j)) := by
  have h0 : expectation m x=expectation n x := same 0
  have h1 : expectation m y=expectation n y := same 1
  have h2 : expectation m (fun j => x j^2)=expectation n (fun j => x j^2) := same 2
  have h3 : expectation m (fun j => x j*y j)=expectation n (fun j => x j*y j) := same 3
  have h4 : expectation m (fun j => y j^2)=expectation n (fun j => y j^2) := same 4
  rw [poly_moments,poly_moments,hm.2,hn.2,h0,h1,h2,h3,h4]

theorem exp_div (m f : J→ℝ) (c : ℝ) :
    expectation m (fun j => f j/c)=expectation m f/c := by
  unfold expectation
  rw [HiddenAtom.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  exact (mul_div_assoc _ _ _).symm

theorem point_approx (x y a d f : ℝ) (a0 : 0≤a) (d0 : 0<d)
    (at0 : x=0 ∧ y=0 → f=d) (atNon : ¬(x=0 ∧ y=0) → |f|≤a) :
    |atom x y-f/(d+a)|≤a/(d+a) := by
  have pos : 0<d+a := by linarith
  classical
  unfold atom
  by_cases zz : x=0 ∧ y=0
  · rw [if_pos zz,at0 zz,show 1-d/(d+a)=a/(d+a) by field_simp [pos.ne'] <;> ring]
    rw [abs_of_nonneg (div_nonneg a0 pos.le)]
  · rw [if_neg zz,zero_sub,abs_neg,abs_div,abs_of_pos pos]
    exact div_le_div_of_nonneg_right (atNon zz) pos.le

theorem from_approx (m n x y f : J→ℝ) (a d : ℝ) (hm : prob m) (hn : prob n)
    (a0 : 0≤a) (d0 : 0<d)
    (at0 : ∀ j, x j=0 ∧ y j=0 → f j=d)
    (atNon : ∀ j, ¬(x j=0 ∧ y j=0) → |f j|≤a)
    (same : expectation m f=expectation n f) :
    |share m x y-share n x y|≤2*(a/(d+a)) := by
  apply upper_width m n (fun j => atom (x j) (y j)) (fun j => f j/(d+a)) hm hn
  · intro j
    exact point_approx _ _ a d _ a0 d0 (at0 j) (atNon j)
  · rw [exp_div,exp_div,same]

theorem low_upper_width (e : ℝ) (he : 0<e) (hle : e≤2/3)
    (m n x y : J→ℝ) (hm : prob m) (hn : prob n)
    (valid : ∀ j, admissible e (x j) (y j)) (same : sameMoments m n x y) :
    |share m x y-share n x y| ≤ lowTarget e := by
  have a0 : 0≤aLow e := sq_nonneg _
  have d0 : 0<dLow e := by
    unfold dLow
    nlinarith
  let f := fun j => nLow e (x j) (y j)
  have at0 : ∀ j, x j=0 ∧ y j=0 → f j=dLow e := by
    rintro j ⟨xx,yy⟩
    simp [f,nLow,dLow,xx,yy]
    ring
  have elsewhere : ∀ j, ¬(x j=0 ∧ y j=0) → |f j|≤aLow e := by
    intro j hh
    obtain ⟨hx,hx',hy,hy',sc⟩ := valid j
    exact low_bound e _ _ he.le (by linarith) hx hx' hy hy' (sc.resolve_left hh)
  have eq : f = fun j => poly (dLow e) (-8*(2+e)) 8 16 (x j) (y j) := by
    funext j; dsimp [f,nLow,dLow,poly]; ring
  have sameN : expectation m f=expectation n f := by rw [eq]; exact same_poly m n x y hm hn same _ _ _ _
  have self : 2*(aLow e/(dLow e+aLow e))=lowTarget e := by
    have he0 : 2+e≠0 := by linarith
    unfold aLow dLow lowTarget
    field_simp [he0]
    ring
  rw [←self]
  exact from_approx m n x y f _ _ hm hn a0 d0 at0 elsewhere sameN

theorem high_upper_width (e : ℝ) (he : 2/3≤e) (hle : e≤1)
    (m n x y : J→ℝ) (hm : prob m) (hn : prob n)
    (valid : ∀ j, admissible e (x j) (y j)) (same : sameMoments m n x y) :
    |share m x y-share n x y| ≤ highTarget e := by
  have e0 : 0<e := by linarith
  have a0 : 0≤aHigh e := mul_nonneg (sq_nonneg _) (by linarith)
  have d0 : 0<dHigh e := mul_pos (pow_pos e0 _) (by linarith)
  let f := fun j => nHigh e (x j) (y j)
  have at0 : ∀ j, x j=0 ∧ y j=0 → f j=dHigh e := by
    rintro j ⟨xx,yy⟩
    simp [f,nHigh,dHigh,xx,yy]
  have elsewhere : ∀ j, ¬(x j=0 ∧ y j=0) → |f j|≤aHigh e := by
    intro j hh
    obtain ⟨hx,hx',hy,hy',sc⟩ := valid j
    exact high_bound e _ _ he hle hx hx' hy hy' (sc.resolve_left hh)
  have eq : f = fun j => poly (dHigh e) (2*e*(e-2)) (2*(1-e)) (-2*(3*e^2-6*e+2)) (x j) (y j) := by
    funext j; dsimp [f,nHigh,dHigh,poly]; ring
  have sameN : expectation m f=expectation n f := by rw [eq]; exact same_poly m n x y hm hn same _ _ _ _
  have self : 2*(aHigh e/(dHigh e+aHigh e))=highTarget e := by
    have hne : 2-e≠0 := by linarith
    rw [show dHigh e+aHigh e=e^2*(2*(2-e)) by unfold dHigh aHigh; ring]
    unfold aHigh highTarget
    field_simp [e0.ne',hne] <;> ring
  rw [←self]
  exact from_approx m n x y f _ _ hm hn a0 d0 at0 elsewhere sameN

#print axioms low_upper_width
#print axioms high_upper_width
end
end HiddenAtom
