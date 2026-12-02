import HighPhase

namespace HiddenAtom.Many.High
open Finset
open scoped BigOperators
noncomputable section

theorem coeff_bounds (K e l : ℝ) (h : e<K) (he1 : e≤1) (hl : 0≤l) (hl1 : l≤1) :
    0≤ccoef K e l ∧ l≤ccoef K e l := by
  have hp : 0≤l*(1-e)/(K-e) := div_nonneg (mul_nonneg hl (sub_nonneg.mpr he1)) (sub_nonneg.mpr h.le)
  unfold ccoef
  constructor <;> linarith

theorem four_corners (K e l : ℝ) (hK : 2≤K) (he : 0<e) (he1 : e≤1)
    (hl : 0≤l) (hl1 : l≤1) (t : ℝ) (ht : t=e ∨ t=1) :
    score K e l t (t*t)≤0 ∧
    score K e l (K-1+t) (K-1+t*t)≤0 := by
  have hp : 0<K-e := by linarith
  have f1 : score K e l e (e*e)=0 := by unfold score G; field_simp [hp.ne']; ring
  have f2 : score K e l K K=0 := by unfold score G; field_simp [hp.ne']; ring
  have f3 : score K e l 1 (1*1)= -((K-1)*(1-e)*(K-e+l))/(K-e) := by
    unfold score G
    field_simp [hp.ne']
    <;> ring
  have f4 : score K e l (K-1+e) (K-1+e*e)=
      -((K-1)*(1-e)*(K-e-l*(2*e-1)))/(K-e) := by
    unfold score G
    field_simp [hp.ne']
    <;> ring
  have hnn : 0≤(K-1)*(1-e) := mul_nonneg (by linarith) (by linarith)
  rcases ht with rfl|rfl
  · rw [f1,f4]
    have hlz : l*(2*t-1)≤l := mul_le_of_le_one_right hl (by linarith)
    exact ⟨le_rfl,div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hnn (by linarith))) hp.le⟩
  · rw [f3]
    have heq : K-1+1=K := by ring
    rw [show (1:ℝ)*1=1 by ring,heq,f2]
    exact ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hnn (by linarith))) hp.le,le_rfl⟩

theorem corner_subtotal {I : Type*} [Fintype I] [DecidableEq I] (u : I) (y : I→ℝ)
    (hy : ∀ j, j≠u → y j=0 ∨ y j=1) :
    ∃ j : ℝ, 0≤j ∧ j≤count (I:=I)-1 ∧
      subtotal y=j+y u ∧ squares y=j+y u*y u := by
  classical
  let S : Finset I := univ.erase u
  let T : Finset I := S.filter (fun i => y i=1)
  let j : ℝ := T.card
  have hcard : (S.card:ℝ)=count (I:=I)-1 := by
    have inU : u ∈ (univ : Finset I) := mem_univ _
    have ea := card_erase_add_one inU
    have ech : (S.card:ℝ)+1=count (I:=I) := by
      unfold count
      simpa [S] using congrArg (fun a : ℕ => (a:ℝ)) ea
    linarith
  have hj : j≤S.card := by unfold j T; exact_mod_cast card_le_card (filter_subset (fun i => y i=1) S)
  have sumY : (∑ i∈S, y i)=j := by
    have loc : ∑ i∈S, y i = ∑ i∈S, (if y i=1 then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro i hi
      rcases hy i (ne_of_mem_erase hi) with z|o
      · simp [z]
      · simp [o]
    rw [loc,←sum_filter]
    simp [T,j]
  refine ⟨j,by positivity,hj.trans_eq hcard,?_,?_⟩
  · unfold subtotal
    rw [←sum_erase_add _ _ (mem_univ u)]
    exact congrArg (· + y u) sumY
  · unfold squares
    rw [←sum_erase_add _ _ (mem_univ u)]
    have eq : (∑ i∈S, y i*y i) = ∑ i∈S, y i := by
      apply sum_congr rfl
      intro i hi
      rcases hy i (ne_of_mem_erase hi) with z|o
      · simp [z]
      · simp [o]
    rw [show (∑ i∈univ.erase u, y i*y i)=(∑ i∈S,y i*y i) from rfl,eq,sumY]

theorem score_le_zero {I : Type*} [DecidableEq I] [Fintype I] (K e l : ℝ)
    (hK : K=count (I:=I)) (hK2 : 2≤K) (he : 0<e) (he1 : e≤1)
    (hl : 0≤l) (hl1 : l≤1) (r : I→ℝ) (hr : domain e r) (hn : ¬∀ i, r i=0) :
    score K e l (subtotal r) (squares r) ≤ 0 := by
  classical
  obtain ⟨u,hu⟩ := hr.2.resolve_left hn
  let lo : I→ℝ := fun i => if i=u then e else 0
  have bnd : ∀ i, lo i≤r i ∧ r i≤(fun _ => (1:ℝ)) i := by
    intro i
    refine ⟨?_,(hr.1 i).2⟩
    by_cases hi : i=u
    · subst i; simpa [lo] using hu
    · simpa [lo,hi] using (hr.1 i).1
  have hke : e<K := by linarith
  obtain ⟨hc,hcl⟩ := coeff_bounds K e l hke he1 hl hl1
  obtain ⟨y,hy,hh⟩ := score_corner (ccoef K e l) (acoef K e l) (e*K) l hcl lo (fun _ => 1) r bnd
  have e1 (x : I→ℝ) :
      score K e l (subtotal x) (squares x) =
        quadraticScore (ccoef K e l) (acoef K e l) (e*K) l x :=
    score_expand K e l _ _ (by linarith)
  rw [e1]
  apply hh.trans
  obtain ⟨j,j0,jK,hS,hQ⟩ := corner_subtotal u y
    (fun i hi => by simpa [lo,hi] using hy i)
  rw [←e1,hS,hQ]
  have jK' : j≤K-1 := by rwa [hK]
  let t := y u
  have ht : t=e ∨ t=1 := by simpa [t,lo] using hy u
  obtain ⟨co0,co1⟩ := four_corners K e l hK2 he he1 hl hl1 t ht
  let c := ccoef K e l
  let a := acoef K e l
  have ex (z : ℝ) : score K e l (z+t) (z+t*t)=
      qd c (2*c*t+a-l) (c*t^2+a*t+e*K-l*t*t) z := by
    rw [score_expand K e l _ _ (by linarith)]
    unfold c a qd
    ring
  change score K e l (j+t) (j+t*t) ≤ 0
  rw [ex]
  apply qd_upper _ _ _ 0 (K-1) _ _ hc j0 jK'
  · rw [←ex]
    simpa using co0
  · rw [←ex]
    exact co1

theorem score_ge_neg_gap {I : Type*} [DecidableEq I] [Fintype I] (h : ℕ)
    (e x : ℝ) (hh : 1≤(h:ℝ)) (he : 0<e) (he1 : e≤1)
    (hx0 : 0≤x) (hx : x≤e/2) (hr : poly h e x=0)
    (r : I→ℝ) (rx : domain e r) :
    -gap (2*(h:ℝ)) e ((h:ℝ)+x) ≤
      score (2*(h:ℝ)) e (slope (2*(h:ℝ)) e x) (subtotal r) (squares r) := by
  let K := 2*(h:ℝ)
  let l := slope K e x
  let c := ccoef K e l
  let a := acoef K e l
  have hke : e<K := by unfold K; linarith
  obtain ⟨hl,hl1⟩ := slope_bounds h e x hh he he1 hx0 hx hr
  obtain ⟨_,hcl⟩ := coeff_bounds K e l hke he1 hl hl1
  have st := stationary h e x hh he1 hx hr
  have al := packed_score_min r rx.1 c a (e*K) l x h hl hcl hx0 (by linarith) st
  have hs := root_sq h e x hh he1 hr
  have left : along c a (e*K) l h x = -gap K e ((h:ℝ)+x) := by
    unfold along
    change c*((h:ℝ)+x)^2+a*((h:ℝ)+x)+e*K-l*((h:ℝ)+x^2)=_
    rw [←score_expand K e l _ _ (by linarith),hs]
    change score K e l ((h:ℝ)+x) (G K e ((h:ℝ)+x))=_
    unfold score gap
    ring
  rw [left] at al
  rw [score_expand K e l _ _ (by linarith)]
  exact al

#print axioms score_le_zero
#print axioms score_ge_neg_gap
end
end HiddenAtom.Many.High
