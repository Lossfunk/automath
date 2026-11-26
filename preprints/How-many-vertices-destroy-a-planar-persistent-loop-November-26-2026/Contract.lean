import ChainModel
import NearestLabels

namespace PlanarVertex
open Relation
variable {F V L : Type*}

def compSetoid (B : F → F → Prop) (sym : Symmetric B) : Setoid F where
  r := ReflTransGen B
  iseqv := ⟨fun _ => .refl,fun p=>p.symmetric sym,fun f g=>f.trans g⟩

abbrev Comp (B : F → F → Prop) (sym : Symmetric B) := Quotient (compSetoid B sym)

def toComp {B : F → F → Prop} (sym : Symmetric B) (a : F) : Comp B sym :=
  Quotient.mk _ a

def quotientEdges {B : F → F → Prop} (sym : Symmetric B)
    (E : V → F → F → Prop) (v : V) (x y : Comp B sym) : Prop :=
  ∃ a b, toComp sym a=x ∧ toComp sym b=y ∧ E v a b

def quotientTerminal {B : F → F → Prop} (sym : Symmetric B)
    (T : F → Prop) (x : Comp B sym) : Prop :=
  ∃ a, T a ∧ toComp sym a=x

def SectorOrder.quotient {B : F → F → Prop} (sym : Symmetric B)
    {E : V → F → F → Prop} (o : SectorOrder F V E) :
    SectorOrder (Comp B sym) V (quotientEdges sym E) where
  n := o.n
  sector := fun v i=>toComp sym (o.sector v i)
  next_edge := by
    intro v i
    exact ⟨_,_,rfl,rfl,o.next_edge _ _⟩
  edges_covered := by
    rintro v _ _ ⟨a,b,rfl,rfl,h⟩
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := o.edges_covered _ _ _ h
    exact ⟨⟨i,congrArg (toComp sym) hi⟩,⟨j,congrArg (toComp sym) hj⟩⟩

lemma quotient_extend_iff {B : F → F → Prop} (sym : Symmetric B)
    (E : V → F → F → Prop) (T : F → Prop) (color : Comp B sym → L) (S : Finset V) :
    Extends (Mixed B (Raw E S)) T (fun a=>color (toComp sym a)) ↔
    Extends (Raw (quotientEdges sym E) S) (quotientTerminal sym T) color := by
  constructor
  · rintro ⟨g,hg,ht⟩
    have hy (a b : F) (r : ReflTransGen B a b) : g a=g b := by
      induction r with
      | refl => rfl
      | tail _ h ih => exact ih.trans (hg _ _ (Or.inl h))
    let f : Comp B sym → L := Quotient.lift g (by intro a b hab; exact hy a b hab)
    refine ⟨f,?_,?_⟩
    · rintro _ _ ⟨v,hv,a,b,rfl,rfl,he⟩
      exact hg _ _ (Or.inr ⟨v,hv,he⟩)
    · rintro _ ⟨a,ha,rfl⟩
      exact ht _ ha
  · rintro ⟨g,hg,ht⟩
    refine ⟨fun a=>g (toComp sym a),?_,?_⟩
    · intro a b h
      rcases h with hb|⟨v,hv,he⟩
      · have he : toComp sym a=toComp sym b := Quotient.sound (ReflTransGen.single hb)
        exact congrArg g he
      · exact hg _ _ ⟨v,hv,a,b,rfl,rfl,he⟩
    · exact fun a ha => ht _ ⟨a,ha,rfl⟩

/-- Optimal deletion for a general labelled class, before contracting initial
open edges. In the output graph the labels are on contracted void nodes. -/
theorem contracted_vertex_budget [Fintype V] [Nonempty L] {B : F → F → Prop}
    (symB : Symmetric B) (E : V → F → F → Prop) (o : SectorOrder F V E)
    (symE : ∀ v, Symmetric (E v)) (T : F → Prop) (color : Comp B symB → L)
    (k : ℕ) :
    (∃ S : Finset V, S.card ≤ k ∧
      ¬ Extends (Mixed B (Raw E S)) T (fun a=>color (toComp symB a))) ↔
    ∃ a b : Comp B symB, quotientTerminal symB T a ∧ quotientTerminal symB T b ∧ color a ≠ color b ∧
      ∃ xs, Trace (o.quotient symB).inc Finset.univ a b xs ∧ xs.length ≤ k := by
  simp_rw [quotient_extend_iff symB E T color]
  have symQ (v : V) : Symmetric (quotientEdges symB E v) := by
    rintro x y ⟨a,b,ha,hb,h⟩
    exact ⟨b,a,hb,ha,symE v h⟩
  exact rotation_deletion_budget _ (o.quotient symB) symQ (quotientTerminal symB T) color k

#print axioms contracted_vertex_budget
end PlanarVertex
