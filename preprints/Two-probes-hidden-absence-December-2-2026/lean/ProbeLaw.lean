import WidthExact

namespace HiddenAtom
noncomputable section
open scoped BigOperators

inductive Probe | x | y deriving DecidableEq

def rate (x y : ℝ) : Probe → ℝ
  | .x => x
  | .y => y

def hit (x y : ℝ) (u : Probe) (b : Bool) : ℝ :=
  if b then rate x y u else 1-rate x y u

inductive Trace
  | none
  | one (a : Probe) (hitA : Bool)
  | two (a : Probe) (hitA : Bool) (b : Probe) (hitB : Bool)

def likelihood (x y : ℝ) : Trace→ℝ
  | .none => 1
  | .one u b => hit x y u b
  | .two u b v c => hit x y u b*hit x y v c

variable {J : Type*} [Fintype J]

def observable (m x y : J→ℝ) (trace : Trace) := expectation m (fun j => likelihood (x j) (y j) trace)

def sameLaw (m n x y : J→ℝ) := ∀ t, observable m x y t=observable n x y t

theorem law_eq_iff (m n x y : J→ℝ) (hm : prob m) (hn : prob n) :
    sameLaw m n x y ↔ sameMoments m n x y := by
  constructor
  · intro h i
    fin_cases i
    · exact h (.one .x true)
    · exact h (.one .y true)
    · simpa [observable,likelihood,hit,rate,moment,pow_two] using h (.two .x true .x true)
    · exact h (.two .x true .y true)
    · simpa [observable,likelihood,hit,rate,moment,pow_two] using h (.two .y true .y true)
  · intro h
    have h0 : expectation m x=expectation n x := h 0
    have h1 : expectation m y=expectation n y := h 1
    have h2 : expectation m (fun j => x j^2)=expectation n (fun j => x j^2) := h 2
    have h3 : expectation m (fun j => x j*y j)=expectation n (fun j => x j*y j) := h 3
    have h4 : expectation m (fun j => y j^2)=expectation n (fun j => y j^2) := h 4
    have h₀ : (∑ j : J,m j)=∑ j : J,n j := hm.2.trans hn.2.symm
    unfold expectation at h0 h1 h2 h3 h4
    rw [show (fun j => m j*x j^2)=(fun j => m j*(x j*x j)) by funext j; ring,
      show (fun j => n j*x j^2)=(fun j => n j*(x j*x j)) by funext j; ring] at h2
    rw [show (fun j => m j*y j^2)=(fun j => m j*(y j*y j)) by funext j; ring,
      show (fun j => n j*y j^2)=(fun j => n j*(y j*y j)) by funext j; ring] at h4
    have h5 : (∑ j : J, m j*(y j*x j))=∑ j : J, n j*(y j*x j) := by
      simpa only [mul_comm (y _) (x _)] using h3
    intro t
    cases t with
    | none => simpa [observable,expectation,likelihood] using h₀
    | one a b =>
      cases a <;> cases b <;>
        simp only [observable,expectation,likelihood,hit,rate,if_true,if_false,Bool.false_eq_true,
          mul_sub,mul_one,Finset.sum_sub_distrib,h₀,h0,h1]
    | two a b c d =>
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp only [observable,expectation,likelihood,hit,rate,if_true,if_false,Bool.false_eq_true,
          sub_mul,mul_sub,one_mul,mul_one,Finset.sum_sub_distrib,h₀,h0,h1,h2,h3,h4,h5]

/-- Same leaf probabilities under every adaptive two-probe strategy,
including its stopping leaves. This is the exact observable fiber. -/
theorem high_risk_exact (e : ℝ) (he : 2/3≤e) (h1 : e≤1) :
    (∀ {K : Type} [Fintype K] (p q x y : K→ℝ), prob p → prob q →
      (∀ j, admissible e (x j) (y j)) → sameLaw p q x y →
      |share p x y-share q x y|≤highTarget e) ∧
    ∃ p q : Fin 6→ℝ, prob p ∧ prob q ∧ (∀ j, admissible e (hx e j) (hy e j)) ∧
      sameLaw p q (hx e) (hy e) ∧ share p (hx e) (hy e)-share q (hx e) (hy e)=highTarget e := by
  constructor
  · intro K ins p q x y hp hq hs hl
    exact high_upper_width e he h1 p q x y hp hq hs ((law_eq_iff p q x y hp hq).mp hl)
  · obtain ⟨p,q,hp,hq,hm,hd⟩ := high_attained e he h1
    exact ⟨p,q,hp,hq,high_admissible e he h1,(law_eq_iff p q _ _ hp hq).mpr hm,hd⟩

theorem low_risk_exact (e : ℝ) (he : 0<e) (h1 : e≤2/3) :
    (∀ {K : Type} [Fintype K] (p q x y : K→ℝ), prob p → prob q →
      (∀ j, admissible e (x j) (y j)) → sameLaw p q x y →
      |share p x y-share q x y|≤lowTarget e) ∧
    ∃ p q : Fin 7→ℝ, prob p ∧ prob q ∧ (∀ j, admissible e (lx e j) (ly e j)) ∧
      sameLaw p q (lx e) (ly e) ∧ share p (lx e) (ly e)-share q (lx e) (ly e)=lowTarget e := by
  constructor
  · intro K ins p q x y hp hq hs hl
    exact low_upper_width e he h1 p q x y hp hq hs ((law_eq_iff p q x y hp hq).mp hl)
  · obtain ⟨p,q,hp,hq,hm,hd⟩ := low_attained e he h1
    exact ⟨p,q,hp,hq,low_admissible e he h1,(law_eq_iff p q _ _ hp hq).mpr hm,hd⟩

#print axioms law_eq_iff
#print axioms high_risk_exact
#print axioms low_risk_exact
end
end HiddenAtom
