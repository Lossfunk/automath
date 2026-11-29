import Graph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace PolyPhase
open scoped BigOperators
variable {V C : Type} {n : ℕ}

def Edge.indexEquiv : Edge V n ≃ (Fin 4 × V × Fin (n+1)) ⊕ V where
  toFun
  | .short v i => .inl (0,v,i)
  | .signal v i => .inl (1,v,i)
  | .outbound v i => .inl (2,v,i)
  | .pad v i => .inl (3,v,i)
  | .start v => .inr v
  invFun
  | .inr v => .start v
  | .inl (j,v,i) => if j = 0 then .short v i else if j = 1 then .signal v i else
      if j = 2 then .outbound v i else .pad v i
  left_inv e := by cases e <;> simp
  right_inv e := by
    rcases e with ⟨j,v,i⟩ | v
    · fin_cases j <;> simp
    · rfl

instance [Fintype V] : Fintype (Edge V n) := Fintype.ofEquiv _ Edge.indexEquiv.symm

theorem card_edges [Fintype V] : Fintype.card (Edge V n) = 4 * (Fintype.card V * (n+1)) + Fintype.card V := by
  rw [Fintype.card_congr Edge.indexEquiv]
  simp

def Edge.loadUnits : Edge V n → ℕ
| .short .. => 2
| _ => 1

lemma weight_correct (e : Edge V n) : e.loadUnits * e.deadline = 4 := by cases e <;> rfl

lemma inbound_units (v : V) (i : Fin (n+1)) : (Edge.inbound v i).loadUnits = 1 := by
  simp only [Edge.inbound]
  split <;> rfl

lemma clause_incidence (F : Formula V C n) (e : Edge V n) (c : C) :
    Edge.left F e = .clause c ↔
      ∃ j, e = .signal (F.port (c,j)).1 (F.port (c,j)).2 := by
  classical
  cases e with
  | signal v i =>
    rw [left_signal]
    simp only [Edge.signal.injEq]
    exact ⟨fun ⟨j,h⟩ => ⟨j,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩,
      fun ⟨j,h,k⟩ => ⟨j,Prod.ext h.symm k.symm⟩⟩
  | outbound v i =>
    simp only [Edge.left]
    split <;> simp
  | short v i => simp [Edge.left]
  | start v => simp [Edge.left]
  | pad v i => simp [Edge.left]

noncomputable def localLoadUnits [Fintype V] (loc : Edge V n → Prop) : ℕ := by
  classical exact ∑ e ∈ Finset.univ.filter loc, e.loadUnits

lemma load_subset [Fintype V] {loc : Edge V n → Prop} {s : Finset (Edge V n)}
    (h : ∀ e, loc e → e ∈ s) : localLoadUnits loc ≤ ∑ e ∈ s, e.loadUnits := by
  classical
  unfold localLoadUnits
  exact Finset.sum_le_sum_of_subset (by intro e he; exact h e (Finset.mem_filter.mp he).2)

lemma load_one_of_unique [Fintype V] {loc : Edge V n → Prop}
    (h : ∀ e f, loc e → loc f → e = f) : localLoadUnits loc ≤ 2 := by
  classical
  by_cases ex : ∃ e, loc e
  · obtain ⟨e,he⟩ := ex
    apply le_trans (load_subset (s := {e}) (fun f hf => Finset.mem_singleton.mpr (h f e hf he)))
    simp only [Finset.sum_singleton]
    cases e <;> norm_num [Edge.loadUnits]
  · have z : (Finset.univ.filter loc) = (∅ : Finset (Edge V n)) := by
      ext e
      simp [show ¬ loc e from fun h => ex ⟨e,h⟩]
    unfold localLoadUnits
    rw [z, Finset.sum_empty]
    decide

theorem right_load_bound [Fintype V] (r : Right V n) :
    localLoadUnits (fun e => e.right = r) ≤ 4 := by
  classical
  by_cases hs : ∃ v i, r = .stage v i
  · obtain ⟨v,i,rfl⟩ := hs
    have h := load_subset (s := {Edge.short v i, .signal v i, .outbound v i})
      (fun e eq => by simpa using (right_stage e v i).mp eq)
    apply le_trans h
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    rfl
  · exact (load_one_of_unique (fun e f a b =>
      right_pendant (a.trans b.symm) (fun v i eq => hs ⟨v,i,a.symm.trans eq⟩))).trans (by decide)

theorem left_load_bound [Fintype V] (F : Formula V C n) (l : Left V C n) :
    localLoadUnits (fun e => e.left F = l) ≤ 4 := by
  classical
  by_cases hs : ∃ v i, l = .stage v i
  · obtain ⟨v,i,rfl⟩ := hs
    have h := load_subset (s := {Edge.short v i, .inbound v i, .pad v i})
      (fun e eq => by simpa using (left_stage F e v i).mp eq)
    apply le_trans h
    rw [Finset.sum_insert (by simp [(inbound_ne_short v i).symm]), Finset.sum_insert (by simp [inbound_ne_pad]),
      Finset.sum_singleton, inbound_units]
    rfl
  · by_cases hc : ∃ c, l = .clause c
    · obtain ⟨c,rfl⟩ := hc
      let f (j : Fin 4) : Edge V n := .signal (F.port (c,j)).1 (F.port (c,j)).2
      have h := load_subset (s := Finset.univ.image f)
        (fun e eq => by
          obtain ⟨j,h⟩ := (clause_incidence F e c).mp eq
          exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,h.symm⟩)
      apply le_trans h
      have hf : Function.Injective f := by
        intro j k eq
        exact congrArg Prod.snd (F.injective (Prod.ext (Edge.signal.inj eq).1 (Edge.signal.inj eq).2))
      rw [Finset.sum_image (fun a _ b _ => fun h => hf h)]
      simp [f, Edge.loadUnits]
    · exact (load_one_of_unique (fun e f a b =>
        left_pendant (a.trans b.symm) (fun v i eq => hs ⟨v,i,a.symm.trans eq⟩)
          (fun c eq => hc ⟨c,a.symm.trans eq⟩))).trans (by decide)

#print axioms card_edges
#print axioms right_load_bound
#print axioms left_load_bound

end PolyPhase
