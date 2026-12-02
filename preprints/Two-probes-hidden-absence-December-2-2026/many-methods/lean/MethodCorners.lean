import MethodPacking
import TwoProbeBound

namespace HiddenAtom.Many
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- Separately endpoint-dominated scores on a finite box reach their maximum
on a corner. Proved by committing one coordinate at a time. -/
theorem corner_rounding (F : (I→ℝ)→ℝ) (lo hi : I→ℝ)
    (single : ∀ x i, lo i≤x i → x i≤hi i →
      F x≤max (F (Function.update x i (lo i))) (F (Function.update x i (hi i))))
    (S : Finset I) :
    ∀ x, (∀ i, lo i≤x i ∧ x i≤hi i) →
      ∃ y, (∀ i, lo i≤y i ∧ y i≤hi i) ∧
      (∀ i∈S, y i=lo i ∨ y i=hi i) ∧
      (∀ i, i∉S → y i=x i) ∧ F x≤F y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro x hx
    exact ⟨x,hx,by simp,fun _ _ => rfl,le_rfl⟩
  | @insert i S hn ih =>
    intro x hx
    let a := Function.update x i (lo i)
    let b := Function.update x i (hi i)
    have ll := single x i (hx i).1 (hx i).2
    have ab (c : ℝ) (hc : c=lo i ∨ c=hi i)
        (inc : F x≤F (Function.update x i c)) :
        ∃ y, (∀ k, lo k≤y k ∧ y k≤hi k) ∧
          (∀ k∈insert i S, y k=lo k ∨ y k=hi k) ∧
          (∀ k, k∉insert i S → y k=x k) ∧ F x≤F y := by
      have bnd : ∀ k, lo k≤(Function.update x i c) k ∧ (Function.update x i c) k≤hi k := by
        intro k
        by_cases h : k=i
        · subst k
          rw [Function.update_self]
          rcases hc with rfl|rfl
          · exact ⟨le_rfl,(hx i).1.trans (hx i).2⟩
          · exact ⟨(hx i).1.trans (hx i).2,le_rfl⟩
        · simpa [Function.update_of_ne h] using hx k
      obtain ⟨y,bndy,isy,out,score⟩ := ih _ bnd
      refine ⟨y,bndy,?_,?_,inc.trans score⟩
      · intro k hk
        rcases mem_insert.mp hk with hi|hm
        · subst k
          rw [out i hn,Function.update_self]
          exact hc
        · exact isy k hm
      · intro k hk
        rw [mem_insert,not_or] at hk
        rw [out k hk.2,Function.update_of_ne hk.1]
    change F x≤max (F a) (F b) at ll
    rcases le_total (F a) (F b) with h|h
    · exact ab (hi i) (Or.inr rfl) (ll.trans_eq (max_eq_right h))
    · exact ab (lo i) (Or.inl rfl) (ll.trans_eq (max_eq_left h))

def quadraticScore (c a b l : ℝ) (r : I→ℝ) :=
  c*(subtotal r)^2+a*subtotal r+b-l*squares r

theorem score_corner (c a b l : ℝ) (cvx : l≤c) (lo hi : I→ℝ) (x : I→ℝ)
    (bx : ∀ i, lo i≤x i ∧ x i≤hi i) :
    ∃ y, (∀ i, y i=lo i ∨ y i=hi i) ∧
      quadraticScore c a b l x≤quadraticScore c a b l y := by
  classical
  have one (r : I→ℝ) (i : I) (rl : lo i≤r i) (rh : r i≤hi i) :
      quadraticScore c a b l r≤max (quadraticScore c a b l (Function.update r i (lo i)))
        (quadraticScore c a b l (Function.update r i (hi i))) := by
    let S := (univ : Finset I).erase i
    let T := ∑ j∈S, r j
    let Q := ∑ j∈S, r j*r j
    have geom (v : ℝ) : quadraticScore c a b l (Function.update r i v) =
        qd (c-l) (2*c*T+a) (c*T^2+a*T+b-l*Q) v := by
      unfold quadraticScore subtotal squares
      rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ _ (mem_univ i)]
      simp only [Function.update_self]
      have e1 : (∑ j∈S, Function.update r i v j)=T := by
        apply sum_congr rfl
        intro j hj
        exact Function.update_of_ne (ne_of_mem_erase hj) v r
      have e2 : (∑ j∈S, Function.update r i v j * Function.update r i v j)=Q := by
        apply sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (ne_of_mem_erase hj)]
      change c*((∑ j∈S, Function.update r i v j)+v)^2+
        a*((∑ j∈S, Function.update r i v j)+v)+b-l*((∑ j∈S,
          Function.update r i v j*Function.update r i v j)+v*v)=_
      rw [e1,e2]
      unfold qd
      ring
    have id : Function.update r i (r i)=r := by
      funext j
      by_cases h : j=i
      · subst j; simp
      · simp [Function.update_of_ne h]
    have hs : quadraticScore c a b l r =
        qd (c-l) (2*c*T+a) (c*T^2+a*T+b-l*Q) (r i) :=
      (congrArg (quadraticScore c a b l) id).symm.trans (geom (r i))
    rw [hs,geom,geom]
    apply qd_upper _ _ _ _ _ _ _ (sub_nonneg.mpr cvx) rl rh
      (le_max_left _ _) (le_max_right _ _)
  obtain ⟨y,_,h,_,le⟩ := corner_rounding (quadraticScore c a b l) lo hi one univ x bx
  exact ⟨y,fun i => h i (mem_univ i),le⟩

#print axioms score_corner
end
end HiddenAtom.Many
