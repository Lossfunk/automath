import Core
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace PolyDensity23
open SimpleGraph

variable {V : Type*} [Fintype V]

/-- Greedy coloring, giving arbitrary colors to vertices not yet in the finite set. -/
lemma greedy [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2) (T : Finset V) :
    ∃ f : V → Fin 3, ∀ a ∈ T, ∀ b ∈ T, G.Adj a b → f a ≠ f b := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert v S hvs ih =>
    obtain ⟨f,hf⟩ := ih
    let bad := (G.neighborFinset v).image f
    have hbad : bad.card ≤ 2 := (Finset.card_image_le).trans (hdeg v)
    obtain ⟨k,hk⟩ : ∃ k : Fin 3, k ∉ bad := by
      by_contra! hn
      have he : bad = Finset.univ := Finset.eq_univ_of_forall hn
      rw [he] at hbad
      simp at hbad
    refine ⟨Function.update f v k, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · have hbv : b ≠ a := hab.ne.symm
      rw [Function.update_self, Function.update_of_ne hbv]
      exact fun hh => hk (Finset.mem_image.mpr ⟨b,(G.mem_neighborFinset _ _).mpr hab,hh.symm⟩)
    · rcases hb with rfl | hb
      · have hav : a ≠ b := hab.ne
        rw [Function.update_self, Function.update_of_ne hav]
        exact fun hh => hk (Finset.mem_image.mpr ⟨a,(G.mem_neighborFinset _ _).mpr hab.symm,hh⟩)
      · have hav : a ≠ v := fun he => hvs (he ▸ ha)
        have hbv : b ≠ v := fun he => hvs (he ▸ hb)
        rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hf a ha b hb hab

/-- The quotient keeps only the inequality edges. -/
def constraintQuotient (E D : SimpleGraph V)
    (h : ∀ a b, D.Adj a b → E.connectedComponentMk a ≠ E.connectedComponentMk b) :
    SimpleGraph E.ConnectedComponent where
  Adj c d := ∃ a b, E.connectedComponentMk a = c ∧
    E.connectedComponentMk b = d ∧ D.Adj a b
  symm := by
    rintro c d ⟨a,b,ha,hb,hab⟩
    exact ⟨b,a,hb,ha,hab.symm⟩
  loopless := by
    rintro c ⟨a,b,ha,hb,hab⟩
    exact h a b hab (ha.trans hb.symm)

noncomputable section
open Classical
local instance (G : SimpleGraph V) : Fintype G.ConnectedComponent :=
  Fintype.ofSurjective G.connectedComponentMk (fun c => Quot.inductionOn c fun a => ⟨a,rfl⟩)
local instance (E : SimpleGraph V) (c : E.ConnectedComponent) : Fintype c.supp :=
  Fintype.ofFinite _

lemma component_port_bound (E D : SimpleGraph V)
    (h : ∀ a b, D.Adj a b → E.connectedComponentMk a ≠ E.connectedComponentMk b)
    (hdeg : ∀ v, (E ⊔ D).degree v ≤ 2) (c : E.ConnectedComponent) :
    (constraintQuotient E D h).degree c ≤ 2 := by
  classical
  let Q := constraintQuotient E D h
  let H := E.induce c.supp
  let Port := Σ a : c.supp, (E ⊔ D).neighborSet a.val
  let mk := E.connectedComponentMk
  let extA (x : Q.neighborSet c) : V := Classical.choose x.property
  let extB (x : Q.neighborSet c) : V := Classical.choose (Classical.choose_spec x.property)
  have ext_spec (x : Q.neighborSet c) :
      mk (extA x) = c ∧ mk (extB x) = x.val ∧ D.Adj (extA x) (extB x) :=
    Classical.choose_spec (Classical.choose_spec x.property)
  let liftI (d : H.Dart) : Port :=
    ⟨d.fst, ⟨d.snd.val, Or.inl d.adj⟩⟩
  let liftE (x : Q.neighborSet c) : Port :=
    ⟨⟨extA x, (ConnectedComponent.mem_supp_iff c _).mpr (ext_spec x).1⟩,
      ⟨extB x, Or.inr (ext_spec x).2.2⟩⟩
  let ends (p : Port) : V × V := (p.1.val, p.2.val)
  have hins : Function.Injective (Sum.elim liftI liftE) := by
    intro u v huv
    have hfst := congrArg (fun p : Port => (ends p).1) huv
    have hsnd := congrArg (fun p : Port => (ends p).2) huv
    cases u with
    | inl du =>
      cases v with
      | inl dv =>
        apply congrArg Sum.inl
        apply Dart.ext
        exact Prod.ext (Subtype.ext hfst) (Subtype.ext hsnd)
      | inr xv =>
        exfalso
        exact h _ _ (ext_spec xv).2.2
          ((congrArg mk hfst).symm.trans
            (((ConnectedComponent.mem_supp_iff c _).mp du.fst.property).trans
              (((ConnectedComponent.mem_supp_iff c _).mp du.snd.property).symm.trans
                (congrArg mk hsnd))))
    | inr xu =>
      cases v with
      | inl dv =>
        exfalso
        exact h _ _ (ext_spec xu).2.2
          ((congrArg mk hfst).trans
            (((ConnectedComponent.mem_supp_iff c _).mp dv.fst.property).trans
              ((ConnectedComponent.mem_supp_iff c _).mp dv.snd.property).symm) |>.trans
                (congrArg mk hsnd).symm)
      | inr xv =>
        apply congrArg Sum.inr
        apply Subtype.ext
        exact (ext_spec xu).2.1.symm.trans ((congrArg mk hsnd).trans (ext_spec xv).2.1)
  have hc := Fintype.card_le_of_injective _ hins
  dsimp only [Port] at hc
  simp only [Fintype.card_sum, Fintype.card_sigma, card_neighborSet_eq_degree,
    dart_card_eq_twice_card_edges] at hc
  have upper : (∑ a : c.supp, (E ⊔ D).degree a.val) ≤ 2 * Fintype.card c.supp := by
    calc
      _ ≤ ∑ _a : c.supp, 2 := Finset.sum_le_sum fun a _ => hdeg a.val
      _ = _ := by simp [Nat.mul_comm]
  have low := c.connected_induce_supp.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at low
  change Fintype.card c.supp ≤ H.edgeFinset.card + 1 at low
  change Q.degree c ≤ 2
  omega

/-- In a finite constraint graph of maximum degree two, equality edges
can be contracted and three colors suffice if no inequality becomes a loop. -/
theorem signed_two_degree_colors (E D : SimpleGraph V)
    (h : ∀ a b, D.Adj a b → E.connectedComponentMk a ≠ E.connectedComponentMk b)
    (hdeg : ∀ v, (E ⊔ D).degree v ≤ 2) :
    ∃ f : V → Fin 3, (∀ a b, E.Adj a b → f a = f b) ∧
      (∀ a b, D.Adj a b → f a ≠ f b) := by
  classical
  let Q := constraintQuotient E D h
  obtain ⟨f,hf⟩ := greedy Q (component_port_bound E D h hdeg) Finset.univ
  refine ⟨fun a => f (E.connectedComponentMk a), ?_, ?_⟩
  · exact fun a b hab => congrArg f (ConnectedComponent.eq.mpr hab.reachable)
  · exact fun a b hab => hf _ (Finset.mem_univ _) _ (Finset.mem_univ _)
      ⟨a,b,rfl,rfl,hab⟩

#print axioms signed_two_degree_colors
end
end PolyDensity23
