import OneEach

namespace HiddenAtom
noncomputable section
open scoped BigOperators

variable {J : Type*} [Fintype J]

def jointLaw (p x y : J→ℝ) (a b : Bool) := observable p x y (.two .x a .y b)
def sameJoint (p q x y : J→ℝ) := ∀ a b, jointLaw p x y a b=jointLaw q x y a b

theorem joint_eq_iff (p q x y : J→ℝ) (hp : prob p) (hq : prob q) :
    sameJoint p q x y ↔ sameMixed p q x y := by
  constructor
  · intro h
    have h11 := h true true
    have h10 := h true false
    have h01 := h false true
    unfold jointLaw observable expectation at h11 h10 h01
    simp only [likelihood,hit,rate,if_true,if_false,Bool.false_eq_true,mul_sub,sub_mul,
      mul_one,one_mul,Finset.sum_sub_distrib] at h11 h10 h01
    refine ⟨?_,?_,h11⟩
    · unfold expectation; linarith
    · unfold expectation; linarith
  · intro h a b
    obtain ⟨h0,h1,h2⟩ := h
    unfold expectation at h0 h1 h2
    have hs : (∑ j : J,p j)=∑ j : J,q j := hp.2.trans hq.2.symm
    cases a <;> cases b <;>
      simp only [jointLaw,observable,expectation,likelihood,hit,rate,if_true,if_false,
        Bool.false_eq_true,mul_sub,sub_mul,mul_one,one_mul,Finset.sum_sub_distrib,hs,h0,h1,h2]

theorem one_each_joint_exact (e : ℝ) (he : 0<e) (h1 : e≤1) :
    (∀ {K : Type} [Fintype K] (p q x y : K→ℝ), prob p → prob q →
      (∀ j, admissible e (x j) (y j)) → sameJoint p q x y →
      |share p x y-share q x y|≤1-e) ∧
    prob (wp e) ∧ prob wq ∧ (∀ j, admissible e (wx j) (wy e j)) ∧
      sameJoint (wp e) wq wx (wy e) ∧ share (wp e) wx (wy e)-share wq wx (wy e)=1-e := by
  constructor
  · intro K inst p q x y hp hq hs hl
    exact one_each_upper e he h1 p q x y hp hq hs ((joint_eq_iff p q x y hp hq).mp hl)
  · obtain ⟨hp,hq,hv,hm,hh⟩ := one_each_attained e he h1
    exact ⟨hp,hq,hv,(joint_eq_iff _ _ _ _ hp hq).mpr hm,hh⟩

def finitePanel (p x y : J→ℝ) (traces : List Trace) : ℝ :=
  (traces.map (observable p x y)).prod

/-- Along a fixed transcript of a deterministic policy, multiply the
independent per-object likelihoods. The full law covers every such path. -/
theorem same_panels (p q x y : J→ℝ) (h : sameLaw p q x y) (ts : List Trace) :
    finitePanel p x y ts=finitePanel q x y ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change observable p x y t * finitePanel p x y ts=observable q x y t * finitePanel q x y ts
    rw [h t,ih]

theorem boundary_agrees : lowTarget (2/3) = highTarget (2/3) := by
  norm_num [lowTarget,highTarget]

#print axioms one_each_joint_exact
#print axioms same_panels
end
end HiddenAtom
