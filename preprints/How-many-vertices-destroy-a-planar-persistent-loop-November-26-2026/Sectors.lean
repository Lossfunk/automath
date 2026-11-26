import StaticBars

namespace PlanarVertex
open Relation
variable {F V L : Type*}

/-- A vertex's incident faces in cyclic order, cut at any sector. For a
geometric disk model, the exterior supplies the missing outer sector. -/
structure SectorOrder (F V : Type*) (E : V → F → F → Prop) where
  n : V → ℕ
  sector : ∀ v, Fin (n v+1) → F
  next_edge : ∀ v (i : Fin (n v)), E v (sector v i.castSucc) (sector v i.succ)
  edges_covered : ∀ v a b, E v a b →
    (∃ i, sector v i=a) ∧ (∃ j, sector v j=b)

def SectorOrder.inc {E : V → F → F → Prop} (o : SectorOrder F V E) (v : V) (a : F) : Prop :=
  ∃ i, o.sector v i=a

lemma SectorOrder.reach_zero {E : V → F → F → Prop} (o : SectorOrder F V E)
    (v : V) (i : Fin (o.n v+1)) :
    ReflTransGen (E v) (o.sector v 0) (o.sector v i) := by
  have go (k : ℕ) (h : k<o.n v+1) :
      ReflTransGen (E v) (o.sector v 0) (o.sector v ⟨k,h⟩) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      have hl : k<o.n v := by omega
      have he := o.next_edge v ⟨k,hl⟩
      exact (ih (by omega)).tail he
  exact go i i.isLt

lemma SectorOrder.bundle {E : V → F → F → Prop} (o : SectorOrder F V E)
    (sym : ∀ v, Symmetric (E v)) (v : V) (a b : F)
    (ha : o.inc v a) (hb : o.inc v b) : ReflTransGen (E v) a b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ((o.reach_zero v i).symmetric (sym v)).trans (o.reach_zero v j)

theorem rotation_deletion_budget [Fintype V] [Nonempty L]
    (E : V → F → F → Prop) (o : SectorOrder F V E)
    (sym : ∀ v, Symmetric (E v)) (T : F → Prop) (lab : F → L) (k : ℕ) :
    (∃ S : Finset V, S.card ≤ k ∧ ¬ Extends (Raw E S) T lab) ↔
    ∃ a b : F, T a ∧ T b ∧ lab a ≠ lab b ∧
      ∃ xs, Trace o.inc Finset.univ a b xs ∧ xs.length ≤ k := by
  exact deletion_iff_radial_budget E o.inc T lab sym o.edges_covered (o.bundle sym) k

theorem rotation_static_budget [Fintype V]
    (E : V → F → F → Prop) (o : SectorOrder F V E)
    (sym : ∀ v, Symmetric (E v))
    (B : F → F → Prop) (late : F → Prop) (present : V → Prop)
    (baseLate : ∀ a b, B a b → late a)
    (inc : ∀ v f, ¬ late f → o.inc v f → present v)
    (a : F) (k : ℕ) :
    (∃ S : Finset V, S.card ≤ k ∧ (∀ v∈S,present v) ∧
      ∃ t, late t ∧ ReflTransGen (Mixed B (Raw E S)) a t) ↔
    ∃ t xs, late t ∧ Trace o.inc Finset.univ a t xs ∧ xs.length ≤ k := by
  exact static_target_budget B E o.inc late present o.edges_covered (o.bundle sym) baseLate inc a k

#print axioms rotation_deletion_budget
#print axioms rotation_static_budget
end PlanarVertex
