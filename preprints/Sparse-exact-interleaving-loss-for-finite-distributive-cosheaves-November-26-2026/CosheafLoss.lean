import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.Hom.Basic
import Mathlib.Order.RelClasses
import Mathlib.Logic.Relation

namespace SparseLoss

variable {P : Type*} [Preorder P]

structure Diagram (P : Type*) [Preorder P] where
  obj : P → Type
  map : ∀ {p q : P}, p ≤ q → obj p → obj q
  ident : ∀ {p} (x : obj p), map le_rfl x = x
  comp : ∀ {p q r} (hpq : p ≤ q) (hqr : q ≤ r) (x : obj p),
    map hqr (map hpq x) = map (hpq.trans hqr) x

variable {F G : Diagram P} (T D : P →o P)
    (delay : ∀ p, p ≤ D p) (φ : ∀ p, F.obj p → G.obj (T p))

def Generated (F : Diagram P) (B : P → Prop) :=
  ∀ p (x : F.obj p), ∃ j, B j ∧ ∃ hjp : j ≤ p, ∃ y : F.obj j, F.map hjp y = x

def Holds {p q : P} (hpq : p ≤ q) : Prop :=
  ∀ x : F.obj p, G.map (delay (T q)) (φ q (F.map hpq x)) =
    G.map ((T.monotone hpq).trans (delay (T q))) (φ p x)

theorem holds_refl (p : P) : Holds T D delay φ (le_refl p) := by
  intro x
  rw [F.ident]

theorem holds_trans {p q r : P} (hpq : p ≤ q) (hqr : q ≤ r)
    (h₁ : Holds T D delay φ hpq) (h₂ : Holds T D delay φ hqr) :
    Holds T D delay φ (hpq.trans hqr) := by
  intro x
  have e₁ := congrArg (G.map (D.monotone (T.monotone hqr))) (h₁ x)
  rw [G.comp, G.comp] at e₁
  have e₂ := h₂ (F.map hpq x)
  rw [F.comp] at e₂
  exact e₂.trans e₁

theorem holds_cancel_prefix {j p q : P} (hjp : j ≤ p) (hpq : p ≤ q)
    (h₁ : Holds T D delay φ hjp) (h₂ : Holds T D delay φ (hjp.trans hpq))
    (y : F.obj j) :
    G.map (delay (T q)) (φ q (F.map hpq (F.map hjp y))) =
      G.map ((T.monotone hpq).trans (delay (T q))) (φ p (F.map hjp y)) := by
  have e₁ := congrArg (G.map (D.monotone (T.monotone hpq))) (h₁ y)
  rw [G.comp, G.comp] at e₁
  rw [F.comp]
  exact (h₂ y).trans e₁.symm

theorem path_le {S : P → P → Prop} (hle : ∀ p q, S p q → p ≤ q)
    {p q : P} (path : Relation.ReflTransGen S p q) : p ≤ q := by
  induction path with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (hle _ _ e)

theorem holds_path {S : P → P → Prop} (hle : ∀ p q, S p q → p ≤ q)
    (hlocal : ∀ p q (e : S p q), Holds T D delay φ (hle p q e))
    {p q : P} (path : Relation.ReflTransGen S p q) (hpq : p ≤ q) :
    Holds T D delay φ hpq := by
  induction path with
  | refl => exact holds_refl T D delay φ _
  | tail pth e ih =>
    rename_i q r
    have hqr := hle q r e
    have hpath : p ≤ q := path_le hle pth
    exact holds_trans T D delay φ hpath hqr (ih hpath) (hlocal q r e)

/-- Exact threshold equivalence for the naturality-square portion of the loss. -/
theorem sparse_threshold {B : P → Prop} {S : P → P → Prop}
    (hle : ∀ p q, S p q → p ≤ q)
    (basisPath : ∀ j p, B j → j ≤ p → Relation.ReflTransGen S j p)
    (gen : Generated F B) :
    (∀ p q (e : S p q), Holds T D delay φ (hle p q e)) ↔
    (∀ p q (hpq : p ≤ q), Holds T D delay φ hpq) := by
  constructor
  · intro loc p q hpq x
    obtain ⟨j,hj,hjp,y,hy⟩ := gen p x
    rw [← hy]
    exact holds_cancel_prefix T D delay φ hjp hpq
      (holds_path T D delay φ hle loc (basisPath j p hj hjp) hjp)
      (holds_path T D delay φ hle loc (basisPath j q hj (hjp.trans hpq)) (hjp.trans hpq)) y
  · intro all p q e
    exact all p q (hle p q e)

section Lattice

variable {L : Type*} [DistribLattice L] [Finite L]

def BinaryPrime (j : L) : Prop := ∀ a b : L, j ≤ a ⊔ b → j ≤ a ∨ j ≤ b

omit [Finite L] in
theorem binaryPrime_of_joinIrreducible {j : L}
    (hj : ∀ a b : L, j = a ⊔ b → j = a ∨ j = b) : BinaryPrime j := by
  intro a b h
  have he : j = (j ⊓ a) ⊔ (j ⊓ b) := by
    rw [← inf_sup_left, inf_eq_left.mpr h]
  rcases hj _ _ he with h | h
  · exact .inl (h.symm ▸ inf_le_right)
  · exact .inr (h.symm ▸ inf_le_right)

/-- The joint-surjectivity part of the binary cosheaf axiom implies
generation. A Set-valued pushout is jointly covered by its two legs. -/
theorem generated_of_binary_covers (F : Diagram L)
    (joint : ∀ a b (x : F.obj (a ⊔ b)),
      (∃ y : F.obj a, F.map le_sup_left y = x) ∨
      (∃ y : F.obj b, F.map le_sup_right y = x)) : Generated F BinaryPrime := by
  classical
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro x
    by_cases h : ∀ a b : L, q = a ⊔ b → q = a ∨ q = b
    · exact ⟨q,binaryPrime_of_joinIrreducible h,le_rfl,x,F.ident x⟩
    · push_neg at h
      obtain ⟨a,b,hab,ha,hb⟩ := h
      subst q
      have hal : a < a ⊔ b := lt_of_le_of_ne le_sup_left (Ne.symm ha)
      have hbl : b < a ⊔ b := lt_of_le_of_ne le_sup_right (Ne.symm hb)
      rcases joint a b x with ⟨y, hy⟩ | ⟨y,hy⟩
      · obtain ⟨j,hj,hja,z,hz⟩ := ih a hal y
        refine ⟨j,hj,hja.trans hal.le,z,?_⟩
        rw [← F.comp hja hal.le, hz]
        exact hy
      · obtain ⟨j,hj,hjb,z,hz⟩ := ih b hbl y
        refine ⟨j,hj,hjb.trans hbl.le,z,?_⟩
        rw [← F.comp hjb hbl.le, hz]
        exact hy

open scoped Classical in
theorem pick_parents (q : L) :
    ∃ parents : List L, parents.length ≤ 2 ∧
      (∀ a ∈ parents, a ⋖ q) ∧
      ∀ j, BinaryPrime j → j < q → ∃ a ∈ parents, j ≤ a := by
  by_cases hm : ∃ a : L, a ⋖ q
  · obtain ⟨a, ha⟩ := hm
    by_cases hm₂ : ∃ b : L, b ⋖ q ∧ a ≠ b
    · obtain ⟨b,hb,hab⟩ := hm₂
      have he : a ⊔ b = q := ha.wcovBy.sup_eq hb.wcovBy hab
      refine ⟨[a,b], by simp, ?_, ?_⟩
      · intro x hx
        simp at hx
        rcases hx with rfl | rfl <;> assumption
      · intro j hj hjq
        rcases hj a b (he ▸ hjq.le) with h | h
        · exact ⟨a, by simp, h⟩
        · exact ⟨b, by simp, h⟩
    · refine ⟨[a], by simp, by simpa using ha, ?_⟩
      intro j _ hjq
      obtain ⟨b,hjb,hb⟩ := exists_le_covBy_of_lt hjq
      have he : a = b := Classical.byContradiction (fun h => hm₂ ⟨b,hb,h⟩)
      exact ⟨a, by simp, he ▸ hjb⟩
  · refine ⟨[], by simp, by simp, ?_⟩
    intro j _ hjq
    obtain ⟨a,_,ha⟩ := exists_le_covBy_of_lt hjq
    exact (hm ⟨a,ha⟩).elim

/-- Uniform choice of at most two incoming cover relations per lattice node,
sufficient for exact delayed naturality for all assignments with generated source. -/
theorem lattice_sparse_exact :
    ∃ parents : L → List L,
      (∀ q, (parents q).length ≤ 2) ∧
      (∀ p q, p ∈ parents q → p ⋖ q) ∧
      ∀ (F G : Diagram L), Generated F BinaryPrime →
      ∀ (T D : L →o L) (delay : ∀ p, p ≤ D p)
        (φ : ∀ p, F.obj p → G.obj (T p)),
        (∀ p q (_h : p ∈ parents q), ∃ hpq : p ≤ q, Holds T D delay φ hpq) ↔
          (∀ p q (hpq : p ≤ q), Holds T D delay φ hpq) := by
  classical
  choose parents hlen hcover hprime using (pick_parents (L := L))
  refine ⟨parents, hlen, fun p q h => hcover q p h, ?_⟩
  intro F G gen T D delay φ
  let S := fun p q => p ∈ parents q
  have hle : ∀ p q, S p q → p ≤ q := fun p q h => (hcover q p h).le
  have bp : ∀ j q, BinaryPrime j → j ≤ q → Relation.ReflTransGen S j q := by
    intro j q hj
    induction q using WellFoundedLT.induction with
    | ind q ih =>
      intro hjq
      rcases hjq.eq_or_lt with rfl | hjq
      · exact .refl
      · obtain ⟨a,ha,hja⟩ := hprime q j hj hjq
        exact (ih a (hcover q a ha).lt hja).tail ha
  rw [← sparse_threshold T D delay φ hle bp gen]
  constructor
  · intro h p q e
    obtain ⟨hpq, hh⟩ := h p q e
    exact hh
  · intro h p q e
    exact ⟨hle p q e, h p q e⟩

section Numeric
variable {A : Type*} [CompleteLinearOrder A]

/-- Interchanging the worst pointwise merging time and the infimum of
simultaneously passing delays. Does not assume thresholds are attained. -/
theorem inf_forall_eq_sup_inf {I : Type*} (test : I → A → Prop)
    (mono : ∀ i, Monotone (test i)) :
    sInf {δ | ∀ i, test i δ} = ⨆ i, sInf {δ | test i δ} := by
  apply le_antisymm
  · by_contra! h
    have hall (i : I) : sInf {δ | test i δ} < sInf {δ | ∀ i, test i δ} :=
      (le_iSup (fun i => sInf {δ | test i δ}) i).trans_lt h
    have hv : (⨆ i, sInf {δ | test i δ}) ≤ sInf {δ | ∀ i, test i δ} := h.le
    by_cases hmid : ∃ b, (⨆ i, sInf {δ | test i δ}) < b ∧
          b < sInf {δ | ∀ i, test i δ}
    · obtain ⟨b,h₁,h₂⟩ := hmid
      have hp : ∀ i, test i b := fun i => by
        obtain ⟨a,ha,hab⟩ := sInf_lt_iff.mp ((le_iSup
          (fun i => sInf {δ | test i δ}) i).trans_lt h₁)
        exact mono i hab.le ha
      exact (not_lt_of_ge (sInf_le (s := {δ | ∀ i, test i δ}) hp)) h₂
    · have hp : ∀ i, test i (⨆ i, sInf {δ | test i δ}) := fun i => by
        obtain ⟨a,ha,hab⟩ := sInf_lt_iff.mp (hall i)
        have ham : a ≤ (⨆ i, sInf {δ | test i δ}) :=
          le_of_not_gt (fun hh => hmid ⟨a,hh,hab⟩)
        exact mono i ham ha
      exact (not_lt_of_ge (sInf_le (s := {δ | ∀ i, test i δ}) hp)) h
  · apply iSup_le
    intro i
    apply le_sInf
    intro δ h
    exact sInf_le (h i)

/-- An individual pointwise merging test at the target of a naturality square. -/
def PointIndex (F : Diagram L) (R : L → L → Prop) :=
  Σ p : L, Σ q : L, Σ _ : PLift (R p q), F.obj p

def pointTest (F G : Diagram L) (T : L →o L) (φ : ∀ p, F.obj p → G.obj (T p))
    (D : A → L →o L) (infl : ∀ δ p, p ≤ D δ p)
    {R : L → L → Prop} (hR : ∀ p q, R p q → p ≤ q)
    (i : PointIndex F R) (δ : A) : Prop :=
  let hpq := hR i.1 i.2.1 i.2.2.1.down
  let x := i.2.2.2
  G.map (infl δ (T i.2.1)) (φ i.2.1 (F.map hpq x)) =
    G.map ((T.monotone hpq).trans (infl δ (T i.2.1))) (φ i.1 x)

omit [Finite L] in
theorem pointTest_mono (F G : Diagram L) (T : L →o L) (φ : ∀ p, F.obj p → G.obj (T p))
    (D : A → L →o L) (infl : ∀ δ p, p ≤ D δ p)
    (step : ∀ p, Monotone (fun δ => D δ p))
    {R : L → L → Prop} (hR : ∀ p q, R p q → p ≤ q) (i : PointIndex F R) :
    Monotone (pointTest F G T φ D infl hR i) := by
  intro a b hab h
  unfold pointTest at h ⊢
  have h' := congrArg (G.map (step (T i.2.1) hab)) h
  rw [G.comp, G.comp] at h'
  exact h'

omit [Finite L] [CompleteLinearOrder A] in
theorem pointTest_all (F G : Diagram L) (T : L →o L) (φ : ∀ p, F.obj p → G.obj (T p))
    (D : A → L →o L) (infl : ∀ δ p, p ≤ D δ p)
    {R : L → L → Prop} (hR : ∀ p q, R p q → p ≤ q) (δ : A) :
    (∀ i, pointTest F G T φ D infl hR i δ) ↔
    (∀ p q (h : R p q), Holds T (D δ) (infl δ) φ (hR p q h)) := by
  constructor
  · intro h p q hr x
    exact h ⟨p,q,⟨hr⟩,x⟩
  · intro h i
    exact h i.1 i.2.1 i.2.2.1.down i.2.2.2

noncomputable def squareLoss (F G : Diagram L) (T : L →o L)
    (φ : ∀ p, F.obj p → G.obj (T p)) (D : A → L →o L)
    (infl : ∀ δ p, p ≤ D δ p) {R : L → L → Prop}
    (hR : ∀ p q, R p q → p ≤ q) : A :=
  ⨆ i, sInf {δ | pointTest F G T φ D infl hR i δ}

/-- Exact worst pointwise merging loss, with one universal choice of parents. -/
theorem lattice_sparse_squareLoss :
    ∃ parents : L → List L,
      (∀ q, (parents q).length ≤ 2) ∧
      ∃ hcover : ∀ p q, p ∈ parents q → p ⋖ q,
      ∀ (F G : Diagram L), Generated F BinaryPrime →
      ∀ (T : L →o L) (φ : ∀ p, F.obj p → G.obj (T p))
        (D : A → L →o L) (infl : ∀ δ p, p ≤ D δ p),
        (∀ p, Monotone (fun δ => D δ p)) →
        squareLoss F G T φ D infl (fun p q e => (hcover p q e).le) =
        squareLoss F G T φ D infl (fun _ _ e => e) := by
  obtain ⟨parents,hlen,hcover,heq⟩ := lattice_sparse_exact (L := L)
  refine ⟨parents,hlen,hcover,?_⟩
  intro F G gen T φ D infl step
  unfold squareLoss
  rw [← inf_forall_eq_sup_inf _ (pointTest_mono _ _ _ _ _ _ step _),
      ← inf_forall_eq_sup_inf _ (pointTest_mono _ _ _ _ _ _ step _)]
  congr 1
  ext δ
  change (∀ i, pointTest F G T φ D infl _ i δ) ↔ (∀ i, pointTest F G T φ D infl _ i δ)
  rw [pointTest_all, pointTest_all]
  exact (forall_congr' fun p => forall_congr' fun q => forall_congr' fun e =>
    show Holds T (D δ) (infl δ) φ (hcover p q e).le ↔
      ∃ hpq : p ≤ q, Holds T (D δ) (infl δ) φ hpq from
      ⟨fun h => ⟨(hcover p q e).le,h⟩,fun ⟨_,h⟩ => h⟩).trans
    (heq F G gen T (D δ) (infl δ) φ)

/-- Exact full assignment loss, leaving the two aggregate triangle losses
unchanged. The same sparse Hasse edges are used in both directions. -/
theorem lattice_sparse_assignmentLoss :
    ∃ parents : L → List L,
      (∀ q, (parents q).length ≤ 2) ∧
      ∃ hcover : ∀ p q, p ∈ parents q → p ⋖ q,
      ∀ (F G : Diagram L), Generated F BinaryPrime → Generated G BinaryPrime →
      ∀ (T : L →o L) (φ : ∀ p, F.obj p → G.obj (T p))
        (ψ : ∀ p, G.obj p → F.obj (T p))
        (D : A → L →o L) (infl : ∀ δ p, p ≤ D δ p),
        (∀ p, Monotone (fun δ => D δ p)) →
      ∀ triangleF triangleG : A,
        squareLoss F G T φ D infl (fun p q e => (hcover p q e).le) ⊔
        squareLoss G F T ψ D infl (fun p q e => (hcover p q e).le) ⊔
        triangleF ⊔ triangleG =
        squareLoss F G T φ D infl (fun _ _ e => e) ⊔
        squareLoss G F T ψ D infl (fun _ _ e => e) ⊔
        triangleF ⊔ triangleG := by
  obtain ⟨parents,hlen,hcover,heq⟩ := lattice_sparse_squareLoss (L := L) (A := A)
  refine ⟨parents,hlen,hcover,?_⟩
  intro F G genF genG T φ ψ D infl step triangleF triangleG
  rw [heq F G genF T φ D infl step, heq G F genG T ψ D infl step]

/-- Joint surjectivity of each binary cover is the Set-cosheaf
consequence used in the exact loss theorem. -/
def BinaryCoverSurj (F : Diagram L) : Prop :=
  ∀ a b (x : F.obj (a ⊔ b)),
    (∃ y : F.obj a, F.map le_sup_left y = x) ∨
    (∃ y : F.obj b, F.map le_sup_right y = x)

/-- End-to-end finite-lattice loss theorem for binary-cover-surjective
diagrams, including Set-valued cosheaves. -/
theorem cosheaf_sparse_assignmentLoss :
    ∃ parents : L → List L,
      (∀ q, (parents q).length ≤ 2) ∧
      ∃ hcover : ∀ p q, p ∈ parents q → p ⋖ q,
      ∀ (F G : Diagram L), BinaryCoverSurj F → BinaryCoverSurj G →
      ∀ (T : L →o L) (φ : ∀ p, F.obj p → G.obj (T p))
        (ψ : ∀ p, G.obj p → F.obj (T p))
        (D : A → L →o L) (infl : ∀ δ p, p ≤ D δ p),
        (∀ p, Monotone (fun δ => D δ p)) →
      ∀ triangleF triangleG : A,
        squareLoss F G T φ D infl (fun p q e => (hcover p q e).le) ⊔
        squareLoss G F T ψ D infl (fun p q e => (hcover p q e).le) ⊔
        triangleF ⊔ triangleG =
        squareLoss F G T φ D infl (fun _ _ e => e) ⊔
        squareLoss G F T ψ D infl (fun _ _ e => e) ⊔
        triangleF ⊔ triangleG := by
  obtain ⟨parents, hlen, hcover, h⟩ := lattice_sparse_assignmentLoss (L := L) (A := A)
  refine ⟨parents, hlen, hcover, ?_⟩
  intro F G Fcov Gcov
  exact h F G (generated_of_binary_covers F Fcov) (generated_of_binary_covers G Gcov)

end Numeric

end Lattice

#print axioms cosheaf_sparse_assignmentLoss
#print axioms generated_of_binary_covers
#print axioms lattice_sparse_assignmentLoss
#print axioms lattice_sparse_squareLoss
#print axioms lattice_sparse_exact
#print axioms sparse_threshold
end SparseLoss
