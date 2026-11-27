import Gates
import Mathlib.Algebra.Polynomial.Roots

open Polynomial
namespace MatrixSign.Optimality
noncomputable section

lemma regExtend {qs : List RP} {p : RP} (hp : AffineRegisters qs p) (q : RP) :
    AffineRegisters (q::qs) p := ⟨0,p,hp, by simp⟩

lemma regInput (qs : List RP) : AffineRegisters qs (X : RP) := by
  induction qs with
  | nil => exact natDegree_X.le
  | cons q qs ih => exact regExtend ih q

lemma regConstant (qs : List RP) (x : ℝ) : AffineRegisters qs (C x) := by
  induction qs with
  | nil => exact (show (C x).natDegree ≤ 1 by simp)
  | cons q qs ih => exact regExtend ih q

lemma regLatest (q : RP) (qs : List RP) : AffineRegisters (q::qs) q :=
  ⟨1,0, by simpa using regConstant qs 0, by simp⟩

lemma regAdd {qs : List RP} {p r : RP} (hp : AffineRegisters qs p) (hr : AffineRegisters qs r) :
    AffineRegisters qs (p+r) := by
  induction qs generalizing p r with
  | nil => exact add_bound hp hr
  | cons q qs ih =>
    obtain ⟨c,l,hl,rfl⟩ := hp
    obtain ⟨a,b,hb,rfl⟩ := hr
    refine ⟨c+a,l+b,ih hl hb,?_⟩
    rw [C_add]
    ring

lemma padBudget {n : ℕ} {p : RP} (hp : ProductBudget n p) : ProductBudget (n+1) p := by
  obtain ⟨q,hq,hp⟩ := hp
  have h0 : AffineRegisters q 0 := by simpa using regConstant q 0
  exact ⟨_, Registers.gate hq h0 h0, regExtend hp _⟩

theorem pad_budget_le {n m : ℕ} {p : RP} (hn : n ≤ m) (h : ProductBudget n p) : ProductBudget m p := by
  induction hn with
  | refl => exact h
  | step _ ih => exact padBudget ih

end
end MatrixSign.Optimality
