import Fixed
import Split
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RankThree
open PolyPhase
open scoped BigOperators
noncomputable section
open Classical

variable {n m : ℕ} (u v : Fin m → Fin n)

def index : Vertex n m ≃ Fin (n+m*25) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv

def unpad : V (n+m*25) ≃ Option (Vertex n m) :=
  (finSuccEquivLast).trans (Equiv.optionCongr index.symm)

def graph (x y : V (n+m*25)) : Prop :=
  ∃ a b, unpad x = some a ∧ unpad y = some b ∧ Link u v a b

def pal (x : V (n+m*25)) : Finset (Fin 10) :=
  match unpad x with | none => lab 0 | some a => tagged a

lemma graph_sym (a b : V (n+m*25)) (h : graph u v a b) : graph u v b a := by
  rcases h with ⟨x,y,hx,hy,ht⟩
  exact ⟨y,x,hy,hx,ht.symm⟩

lemma pal_cards (a : V (n+m*25)) : (pal a).card = 4 := by
  unfold pal
  split
  · exact lab_card 0
  · exact tag_card _

lemma pal_sep (a b : V (n+m*25)) (hab : graph u v a b) : Disjoint (pal a) (pal b) := by
  rcases hab with ⟨x,y,hx,hy,h⟩
  simp only [pal,hx,hy]
  exact tag_disjoint u v x y h

lemma graph_no_loop (a : V (n+m*25)) (h : graph u v a a) : False := by
  have hi : (pal a).Nonempty := Finset.card_pos.mp (by rw [pal_cards]; decide)
  obtain ⟨i,hi⟩ := hi
  exact (Finset.disjoint_left.mp (pal_sep u v a a h)) hi hi

lemma pad_colors : Colorable (graph u v) ↔ Colorable (Link u v) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun x => f (unpad.symm (some x)), fun a b h => hf _ _ ?_⟩
    exact ⟨a,b,Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _,h⟩
  · rintro ⟨f,hf⟩
    refine ⟨fun x => (unpad x).elim 0 f, ?_⟩
    rintro a b ⟨x,y,hx,hy,h⟩
    simpa [hx,hy] using hf _ _ h

abbrev Task (n m : ℕ) := T (n+m*25)

def Conflict (a b : Task n m) : Prop := Cflt (graph u v) a b

def Assignment (a : Task n m) : Finset (Fin 10) := certLabel pal a

/-- Ten explicitly given slot sets, each with mass 1/12, and exact
coverage: each long occurs four times and each short occurs six. -/
lemma fractional_certificate :
    (∀ a b, Conflict u v a b → Disjoint (Assignment a) (Assignment b)) ∧
    (∀ a : Task n m, (Assignment a).card = if isShort a then 6 else 4) := by
  constructor
  · exact fun a b h => cert_compatible (graph u v) pal (pal_sep u v) h
  · exact cert_size pal pal_cards

lemma explicit_mass :
    (∑ _ : Fin 10, (1 : ℚ)/12) = 5/6 := by
  norm_num [Finset.sum_const,nsmul_eq_mul]

lemma explicit_coverage (a : Task n m) :
    (∑ i : Fin 10, if i ∈ Assignment a then (1 : ℚ)/12 else 0) =
      if isShort a then 1/2 else 1/3 := by
  have hc : (Assignment a).card = if isShort a then 6 else 4 :=
    cert_size pal pal_cards a
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,hc]
  by_cases h : isShort a <;> norm_num [h]

/-- At least one mixed conflict exists even for the empty input,
forcing total mass at least 5/6. -/
lemma mixed_pair_exists :
    ∃ a b : Task n m, ¬ isShort a ∧ isShort b ∧ Conflict u v a b := by
  refine ⟨lng 0 (0 : S (n+m*25)).castSucc, sht 0 0, id, trivial, ?_⟩
  exact links0 (graph u v) 0 0

lemma fractional_lower_bound {I : Type*} [Fintype I] (on : I → Task n m → Prop)
    (w : I → ℚ) (wn : ∀ i, 0 ≤ w i)
    (compatible : ∀ i a b, Conflict u v a b → ¬(on i a ∧ on i b))
    (cover : ∀ a, (if isShort a then (1:ℚ)/2 else 1/3) ≤
      ∑ i, if on i a then w i else 0) : (5:ℚ)/6 ≤ ∑ i, w i := by
  obtain ⟨a,b,ha,hb,h⟩ := mixed_pair_exists u v
  have hp (i : I) : ((if on i a then w i else 0) + (if on i b then w i else 0)) ≤ w i := by
    have hno := compatible i a b h
    by_cases hx : on i a <;> by_cases hy : on i b
    · exact False.elim (hno ⟨hx,hy⟩)
    all_goals simp [hx,hy,wn]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp i)
  rw [Finset.sum_add_distrib] at hsum
  have hca := cover a
  have hcb := cover b
  simp only [ha,hb,if_true,if_false] at hca hcb
  linarith

/-- Structural polynomial-size reduction. The graph is loopless and
symmetric; a unique resource for each undirected conflict gives
at most three resources per task and two tasks per resource. -/
theorem reduction :
    (Solvable isShort (Conflict u v) ↔ ∃ f : Fin n → C, ∀ e, f (u e) ≠ f (v e)) ∧
    (∀ a b : Task n m, Conflict u v a b → Conflict u v b a) ∧
    (∀ a : Task n m, ¬ Conflict u v a a) ∧
    (∀ a : Task n m, (Finset.univ.filter (Conflict u v a)).card ≤ 3) ∧
    (Fintype.card (Task n m) = (n+m*25+1)*(2*(n+m*25)+3)) ∧
    (∀ a b, Conflict u v a b → Disjoint (Assignment a) (Assignment b)) ∧
    (∀ a : Task n m, (Assignment a).card = if isShort a then 6 else 4) ∧
    (Solvable isShort (Conflict u v) ↔ SolvableThree isShort (Conflict u v)) := by
  have h := (schedule_color_iff (graph u v)).trans
    ((pad_colors u v).trans (color_equiv u v gadget_equal))
  refine ⟨h, ?_, ?_, ?_, ?_, (fractional_certificate u v).1,
    (fractional_certificate u v).2, schedule_three_iff _ _ (no_two_shorts (graph u v))⟩
  · exact fun _ _ h => Cflt_sym (graph u v) (graph_sym u v) h
  · exact Cflt_irrefl (graph u v) (graph_no_loop u v)
  · exact degree_bound (graph u v)
  · simp only [Task,T,V,L,S,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring

#print axioms reduction
#print axioms fractional_lower_bound
#print axioms explicit_coverage
#print axioms explicit_mass
end
end RankThree
