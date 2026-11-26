import Sectors
import Mathlib.Algebra.Group.Basic

namespace PlanarVertex
open Relation
variable {F V A L : Type*}

/-- The oriented edge difference of a face potential. Exterior is a face
in this model, normally normalized to zero on a specified terminal. -/
def boundary [AddGroup L] (left right : A → F) (g : F → L) (e : A) : L :=
  g (left e) - g (right e)

def OpenPair (left right : A → F) (openEdge : A → Prop) (a b : F) : Prop :=
  ∃ e, openEdge e ∧ ((a=left e ∧ b=right e) ∨ (a=right e ∧ b=left e))

/-- One may change a filling only by a 2-chain supported on the filled
triangles; the resulting edge chain must vanish on all forbidden edges. -/
def HasRepresentative [AddGroup L] (left right : A → F) (openEdge : A → Prop)
    (T : F → Prop) (original : F → L) : Prop :=
  ∃ change : F → L, (∀ f, T f → change f=0) ∧
    ∀ e, openEdge e → boundary left right (fun f=>original f+change f) e=0

theorem representative_iff_extends [AddCommGroup L] (left right : A → F)
    (openEdge : A → Prop) (T : F → Prop) (original : F → L) :
    HasRepresentative left right openEdge T original ↔ Extends (OpenPair left right openEdge) T original := by
  constructor
  · rintro ⟨c,hc,he⟩
    refine ⟨fun f => original f+c f, ?_,fun f hf => by simp [hc f hf]⟩
    rintro a b ⟨e,ho,hab⟩
    have h := sub_eq_zero.mp (he e ho)
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm
  · rintro ⟨g,hg,ht⟩
    refine ⟨fun f => g f-original f,fun f hf => sub_eq_zero.mpr (ht f hf),?_⟩
    intro e he
    have h := hg _ _ ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩
    have hswap (f : F) : original f + (g f-original f)=g f := by rw [add_comm,sub_add_cancel]
    simpa only [boundary,hswap] using sub_eq_zero.mpr h

def SingleTerminal [Zero L] [One L] [DecidableEq F] (a f : F) : L :=
  if f=a then 1 else 0

theorem singleton_labels_conflict [Zero L] [One L] [DecidableEq F] {R : F → F → Prop}
    (sym : Symmetric R) (late : F → Prop) (a : F) (ha : ¬ late a)
    (hne : (1:L)≠0) :
    ¬ Extends R (fun f=> f=a ∨ late f) (SingleTerminal (L:=L) a) ↔
      ∃ t, late t ∧ ReflTransGen R a t := by
  classical
  letI : Nonempty L := ⟨0⟩
  rw [extends_iff_compatible sym]
  push_neg
  constructor
  · rintro ⟨x,y,hx,hy,hxy,hne'⟩
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact False.elim (hne' rfl)
    · exact ⟨y,hy,hxy⟩
    · exact ⟨x,hx,hxy.symmetric sym⟩
    · have hxa : x≠a := fun h=>ha (h ▸ hx)
      have hya : y≠a := fun h=>ha (h ▸ hy)
      exact False.elim (hne' (by simp [SingleTerminal,hxa,hya]))
  · rintro ⟨t,ht,hrt⟩
    have hta : t≠a := fun h=>ha (h ▸ ht)
    exact ⟨a,t,Or.inl rfl,Or.inr ht,hrt,by simpa [SingleTerminal,hta] using hne⟩

/-- The fixed-filtration scoring theorem in the finite face-incidence model. -/
theorem finite_bar_deletion_certificate [DecidableEq F] [Fintype V] [Zero L] [One L]
    (E : V → F → F → Prop) (o : SectorOrder F V E)
    (sym : ∀ v, Symmetric (E v)) (B : F → F → Prop) (symB : Symmetric B)
    (late : F → Prop) (present : V → Prop)
    (baseLate : ∀ a b, B a b → late a)
    (inc : ∀ v f, ¬ late f → o.inc v f → present v)
    (a : F) (ha : ¬ late a) (hne : (1:L)≠0) (k : ℕ) :
    (∃ S : Finset V, S.card ≤ k ∧ (∀ v∈S,present v) ∧
      ¬ Extends (Mixed B (Raw E S)) (fun f=>f=a ∨ late f) (SingleTerminal (L:=L) a)) ↔
    ∃ t xs, late t ∧ Trace o.inc Finset.univ a t xs ∧ xs.length ≤ k := by
  have h (S : Finset V) : Symmetric (Mixed B (Raw E S)) := by
    intro x y he
    rcases he with he|⟨v,hv,he⟩
    · exact Or.inl (symB he)
    · exact Or.inr ⟨v,hv,sym v he⟩
  simp_rw [singleton_labels_conflict (h _) late a ha hne]
  exact rotation_static_budget E o sym B late present baseLate inc a k

#print axioms representative_iff_extends
#print axioms finite_bar_deletion_certificate
end PlanarVertex
