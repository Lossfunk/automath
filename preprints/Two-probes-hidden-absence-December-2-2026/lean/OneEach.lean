import ProbeLaw

namespace HiddenAtom
noncomputable section
open scoped BigOperators
variable {J : Type*} [Fintype J]

def sameMixed (p q x y : J→ℝ) :=
  expectation p x=expectation q x ∧
  expectation p y=expectation q y ∧
  expectation p (fun j => x j*y j)=expectation q (fun j => x j*y j)

def nMix (e x y : ℝ) : ℝ := (1+e-2*x)*(1+e-2*y)
def dMix (e : ℝ) : ℝ := (1+e)^2
def aMix (e : ℝ) : ℝ := (1+e)*(1-e)

theorem mix_point_bound (e x y : ℝ) (he : 0≤e) (h1 : e≤1)
    (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1) (h : e≤x ∨ e≤y) :
    |nMix e x y|≤aMix e := by
  have all : ∀ z : ℝ, 0≤z → z≤1 → |1+e-2*z|≤1+e := by
    intro z l r; rw [abs_le]; constructor <;> linarith
  have present : ∀ z : ℝ, e≤z → z≤1 → |1+e-2*z|≤1-e := by
    intro z l r; rw [abs_le]; constructor <;> linarith
  rw [nMix,abs_mul,aMix]
  rcases h with h|h
  · rw [mul_comm (1+e)]
    exact mul_le_mul (present x h hx') (all y hy hy') (abs_nonneg _) (by linarith)
  · exact mul_le_mul (all x hx hx') (present y h hy') (abs_nonneg _) (by linarith)

theorem one_each_upper (e : ℝ) (he : 0<e) (h1 : e≤1)
    (p q x y : J→ℝ) (hp : prob p) (hq : prob q)
    (valid : ∀ j, admissible e (x j) (y j)) (same : sameMixed p q x y) :
    |share p x y-share q x y|≤1-e := by
  let f := fun j => nMix e (x j) (y j)
  have at0 : ∀ j, x j=0 ∧ y j=0 → f j=dMix e := by
    rintro j ⟨ex,ey⟩
    simp [f,nMix,dMix,ex,ey,pow_two]
  have at1 : ∀ j, ¬(x j=0 ∧ y j=0) → |f j|≤aMix e := by
    intro j hj
    obtain ⟨hx,hx',hy,hy',h⟩ := valid j
    exact mix_point_bound e _ _ he.le h1 hx hx' hy hy' (h.resolve_left hj)
  have eq : f = fun j => poly (dMix e) (-2*(1+e)) 0 4 (x j) (y j) := by
    funext j; dsimp [f,nMix,dMix,poly]; ring
  have sn : expectation p f=expectation q f := by
    rw [eq,poly_moments,poly_moments,hp.2,hq.2,same.1,same.2.1,same.2.2]
    ring
  have ap : 0≤aMix e := mul_nonneg (by linarith) (by linarith)
  have dp : 0<dMix e := pow_pos (by linarith) _
  have hd : dMix e+aMix e=2*(1+e) := by unfold dMix aMix; ring
  have result := from_approx p q x y f _ _ hp hq ap dp at0 at1 sn
  have ident : 2*(aMix e/(dMix e+aMix e))=1-e := by
    rw [hd,aMix]
    field_simp [show 1+e≠0 by linarith]
    ring
  rwa [ident] at result

def wx : Fin 3→ℝ := ![0,0,0]
def wy (e : ℝ) : Fin 3→ℝ := ![0,e,1]
def wp (e : ℝ) : Fin 3→ℝ := ![1-e,0,e]
def wq : Fin 3→ℝ := ![0,1,0]

theorem one_each_attained (e : ℝ) (he : 0<e) (h1 : e≤1) :
    prob (wp e) ∧ prob wq ∧ (∀ j, admissible e (wx j) (wy e j)) ∧
    sameMixed (wp e) wq wx (wy e) ∧ share (wp e) wx (wy e)-share wq wx (wy e)=1-e := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · intro j
    have h : 0≤1-e := by linarith
    fin_cases j <;> simp [wp,h,he.le]
  · simp [wp,Fin.sum_univ_succ]
  · intro j; fin_cases j <;> simp [wq]
  · simp [wq,Fin.sum_univ_succ]
  · intro j; fin_cases j <;> simp [wx,wy,admissible,he.le,h1]
  · simp [sameMixed,expectation,wx,wy,wp,wq,Fin.sum_univ_succ]
  · simp [share,expectation,wx,wy,wp,wq,Fin.sum_univ_succ,atom,he.ne']

theorem strict_gain_low (e : ℝ) (he : 0<e) (hl : e≤2/3) :
    lowTarget e<1-e := by
  have hp : 0<(2+e)^2 := pow_pos (by linarith) _
  apply (div_lt_iff₀ hp).2
  have q : 0<4-4*e-e^2 := by
    have b := mul_nonneg (show 0≤e by linarith) (show 0≤2/3-e by linarith)
    nlinarith
  nlinarith [mul_pos he q]

theorem strict_gain_high (e : ℝ) (he : e<1) : highTarget e<1-e := by
  unfold highTarget
  apply (div_lt_iff₀ (show 0<2-e by linarith)).2
  nlinarith [sq_pos_of_ne_zero (show 1-e≠0 by linarith)]

#print axioms one_each_upper
#print axioms one_each_attained
#print axioms strict_gain_low
#print axioms strict_gain_high
end
end HiddenAtom
