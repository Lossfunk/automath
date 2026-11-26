import Contract

namespace PlanarVertex
open Relation
variable {F V A L : Type*}

structure Incidence (F V A : Type*) where
  left : A → F
  right : A → F
  incident : V → A → Prop
  missing : A → Prop

namespace Incidence
variable (Q : Incidence F V A)
def base : F → F → Prop := OpenPair Q.left Q.right Q.missing
def star (v : V) : F → F → Prop := OpenPair Q.left Q.right (Q.incident v)
def forbidden (S : Finset V) (e : A) : Prop := Q.missing e ∨ ∃ v∈S,Q.incident v e

theorem open_pair_symm (l r : A → F) (openEdge : A → Prop) : Symmetric (OpenPair l r openEdge) := by
  rintro a b ⟨e,he,h⟩
  exact ⟨e,he,h.elim (fun t=>Or.inr ⟨t.2,t.1⟩) (fun t=>Or.inl ⟨t.2,t.1⟩)⟩

theorem base_symm : Symmetric Q.base := open_pair_symm _ _ _
theorem star_symm (v : V) : Symmetric (Q.star v) := open_pair_symm _ _ _

theorem open_mixed (S : Finset V) : OpenPair Q.left Q.right (Q.forbidden S) = Mixed Q.base (Raw Q.star S) := by
  funext a b
  apply propext
  constructor
  · rintro ⟨e,h,hab⟩
    rcases h with hm|⟨v,hv,hi⟩
    · exact Or.inl ⟨e,hm,hab⟩
    · exact Or.inr ⟨v,hv,e,hi,hab⟩
  · rintro (⟨e,hm,hab⟩|⟨v,hv,e,hi,hab⟩)
    · exact ⟨e,Or.inl hm,hab⟩
    · exact ⟨e,Or.inr ⟨v,hv,hi⟩,hab⟩

theorem ordinary_class_formula [Fintype V] [AddCommGroup L]
    (o : SectorOrder F V Q.star) (T : F → Prop) (color : Comp Q.base Q.base_symm → L) (k : ℕ) :
    (∃ S : Finset V, S.card≤k ∧
      ¬ HasRepresentative Q.left Q.right (Q.forbidden S) T (fun f=>color (toComp Q.base_symm f))) ↔
    ∃ a b : Comp Q.base Q.base_symm,
      quotientTerminal Q.base_symm T a ∧ quotientTerminal Q.base_symm T b ∧ color a≠color b ∧
      ∃ xs, Trace (o.quotient Q.base_symm).inc Finset.univ a b xs ∧ xs.length≤k := by
  simp_rw [representative_iff_extends,Q.open_mixed]
  exact contracted_vertex_budget Q.base_symm Q.star o Q.star_symm T color k

theorem finite_bar_formula [Fintype V] [DecidableEq F] [AddCommGroup L] [One L]
    (o : SectorOrder F V Q.star) (late : F → Prop) (present : V → Prop)
    (baseLate : ∀ a b, Q.base a b → late a)
    (inc : ∀ v f, ¬ late f → o.inc v f → present v)
    (a : F) (ha : ¬ late a) (hne : (1:L)≠0) (k : ℕ) :
    (∃ S : Finset V, S.card≤k ∧ (∀ v∈S,present v) ∧
      ¬ HasRepresentative Q.left Q.right (Q.forbidden S) (fun f=>f=a ∨ late f) (SingleTerminal (L:=L) a)) ↔
    ∃ t xs, late t ∧ Trace o.inc Finset.univ a t xs ∧ xs.length≤k := by
  simp_rw [representative_iff_extends,Q.open_mixed]
  exact finite_bar_deletion_certificate Q.star o Q.star_symm Q.base Q.base_symm late present baseLate inc a ha hne k


theorem finite_bar_radial_distance [Fintype V] [DecidableEq F] [AddCommGroup L] [One L]
    (o : SectorOrder F V Q.star) (late : F → Prop) (present : V → Prop)
    (baseLate : ∀ a b, Q.base a b → late a)
    (inc : ∀ v f, ¬ late f → o.inc v f → present v)
    (a : F) (ha : ¬ late a) (hne : (1:L)≠0) (k : ℕ) :
    (∃ S : Finset V, S.card≤k ∧ (∀ v∈S,present v) ∧
      ¬ HasRepresentative Q.left Q.right (Q.forbidden S) (fun f=>f=a ∨ late f) (SingleTerminal (L:=L) a)) ↔
    ∃ t n, late t ∧ Steps (radialAdj o.inc Finset.univ) (.inl a) (.inl t) n ∧ n≤2*k := by
  rw [finite_bar_formula Q o late present baseLate inc a ha hne k]
  constructor
  · rintro ⟨t,xs,ht,hp,hlen⟩
    exact ⟨t,2*xs.length,ht,trace_is_radial_walk _ _ hp,by omega⟩
  · rintro ⟨t,n,ht,hp,hlen⟩
    obtain ⟨xs,hx,he⟩ := radial_walk_is_trace _ _ hp
    exact ⟨t,xs,ht,hx,by omega⟩

theorem class_radial_distance [Fintype V] [AddCommGroup L]
    (o : SectorOrder F V Q.star) (T : F → Prop) (color : Comp Q.base Q.base_symm → L) (k : ℕ) :
    (∃ S : Finset V, S.card≤k ∧
      ¬ HasRepresentative Q.left Q.right (Q.forbidden S) T (fun f=>color (toComp Q.base_symm f))) ↔
    ∃ a b : Comp Q.base Q.base_symm,
      quotientTerminal Q.base_symm T a ∧ quotientTerminal Q.base_symm T b ∧ color a≠color b ∧
      ∃ n, Steps (radialAdj (o.quotient Q.base_symm).inc Finset.univ) (.inl a) (.inl b) n ∧ n≤2*k := by
  rw [ordinary_class_formula Q o T color k]
  constructor
  · rintro ⟨a,b,ha,hb,hd,xs,hp,hlen⟩
    exact ⟨a,b,ha,hb,hd,2*xs.length,trace_is_radial_walk _ _ hp,by omega⟩
  · rintro ⟨a,b,ha,hb,hd,n,hp,hlen⟩
    obtain ⟨xs,hx,he⟩ := radial_walk_is_trace _ _ hp
    exact ⟨a,b,ha,hb,hd,xs,hx,by omega⟩

#print axioms ordinary_class_formula
#print axioms finite_bar_formula
#print axioms finite_bar_radial_distance
#print axioms class_radial_distance
end Incidence
end PlanarVertex
