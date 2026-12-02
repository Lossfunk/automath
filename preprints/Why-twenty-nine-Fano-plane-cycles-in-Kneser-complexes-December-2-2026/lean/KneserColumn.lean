import SixSupportLocal
import RelativeCone

namespace KneserIntegral.KneserColumn
open SignedFaces SixSupport
variable {I : Type*} [DecidableEq I]
abbrev Triple (I : Type*) [DecidableEq I] := {t : Finset I // t.card = 3}
variable [LinearOrder (Triple I)]
local instance (priority := 2000) : DecidableEq (Triple I) := LinearOrder.toDecidableEq

def intersects (a b : Triple I) : Prop := (a.val ∩ b.val).Nonempty

theorem intersects_symm {a b : Triple I} (h : intersects a b) :
    intersects b a := by simpa only [intersects,Finset.inter_comm] using h

def pairwiseMeet (b : Finset (Triple I)) : Prop :=
    ∀ t ∈ b, ∀ u ∈ b, intersects t u

def large (E : Finset (Finset I)) (S : Finset I) (b : Finset (Triple I)) : Prop :=
    ∀ t ∈ b, tripleIn E S t.val

theorem mutual_closed : ∀ b : Finset (Triple I), pairwiseMeet b → ∀ i, pairwiseMeet (b.erase i) :=
    fun _ hb _ _ ht _ hu => hb _ (Finset.mem_of_mem_erase ht) _ (Finset.mem_of_mem_erase hu)

theorem large_closed (E : Finset (Finset I)) (S : Finset I) :
    ∀ b, large E S b → ∀ i, large E S (b.erase i) :=
    fun _ hb _ _ ht => hb _ (Finset.mem_of_mem_erase ht)

theorem large_insert (E : Finset (Finset I)) (S : Finset I)
    (a : Triple I) (ha : tripleIn E S a.val) :
    ∀ b, large E S b → large E S (insert a b) := by
  intro b hb t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact ha
  · exact hb _ ht

def small (E : Finset (Finset I)) (S : Finset I) (b : Finset (Triple I)) : Prop :=
    large E S b ∧ pairwiseMeet b

theorem small_closed (E : Finset (Finset I)) (S : Finset I) :
    ∀ b, small E S b → ∀ i, small E S (b.erase i) :=
    fun b hb i => ⟨large_closed E S b hb.1 i,mutual_closed b hb.2 i⟩

theorem small_insert (E : Finset (Finset I)) (S : Finset I)
    (a : Triple I) (ha : tripleIn E S a.val)
    (hapex : ∀ t, tripleIn E S t → (a.val ∩ t).Nonempty) :
    ∀ b, small E S b → small E S (insert a b) := by
  intro b hb
  refine ⟨large_insert E S a ha b hb.1,?_⟩
  intro t ht u hu
  rcases Finset.mem_insert.mp ht with htA | htB
  · rw [htA]
    rcases Finset.mem_insert.mp hu with huA | huB
    · rw [huA]
      exact hapex _ ha
    · exact hapex u.val (hb.1 u huB)
  · rcases Finset.mem_insert.mp hu with huA | huB
    · rw [huA]
      exact intersects_symm (a:=a) (b:=t) (hapex t.val (hb.1 t htB))
    · exact hb.2 t htB u huB

variable [Fintype I]
noncomputable instance : Fintype (Triple I) := Fintype.ofFinite _

noncomputable def column (E : Finset (Finset I)) (S : Finset I) :=
    relative (large E S) (small E S) (large_closed E S) (small_closed E S)

theorem column_acyclic_of_intersect (E : Finset (Finset I)) (S : Finset I)
    (h : ∀ a b, tripleIn E S a → tripleIn E S b → (a∩b).Nonempty) :
    (column E S).Acyclic := by
  intro x _
  refine ⟨0,?_⟩
  funext b
  exfalso
  exact b.property ⟨b.val.property,fun t ht u hu => h _ _ (b.val.property _ ht) (b.val.property _ hu)⟩

theorem column_acyclic_of_apex (E : Finset (Finset I)) (S : Finset I)
    (h : ∃ a, tripleIn E S a ∧ ∀ t, tripleIn E S t → (a∩t).Nonempty) :
    (column E S).Acyclic := by
  obtain ⟨a,ha,hcone⟩ := h
  let apex : Triple I := ⟨a,ha.1.1⟩
  exact relative_cone_acyclic _ _ apex _ _ (large_insert E S apex ha) (small_insert E S apex ha hcone)

theorem column_acyclic_or_supported (E : Finset (Finset I)) (S : Finset I)
    (hS : S.card = 6) (hES : support E ⊆ S)
    (edges : ∀ e∈E, e.card=2) (ne : E.Nonempty) :
    (column E S).Acyclic ∨ (support E = S ∧ ∀ t, tripleCover E t → t ⊆ S) := by
  rcases local_interaction_trichotomy E hS hES edges ne with h | h | h
  · exact Or.inl (column_acyclic_of_intersect E S h)
  · exact Or.inl (column_acyclic_of_apex E S h)
  · exact Or.inr h

theorem global_acyclic_or_supported (E : Finset (Finset I))
    (hI : 3 ≤ Fintype.card I) (edges : ∀ e∈E, e.card=2) (ne : E.Nonempty) :
    (column E Finset.univ).Acyclic ∨ ((support E).card=6 ∧ ∀ t, tripleCover E t → t ⊆ support E) := by
  rcases interaction_trichotomy E hI edges ne with h | h | h
  · exact Or.inl (column_acyclic_of_intersect E _ (fun a b ha hb => h a b ha.1 hb.1))
  · obtain ⟨a,ha,hu⟩ := h
    exact Or.inl (column_acyclic_of_apex E _ ⟨a,⟨ha,Finset.subset_univ _⟩,fun t ht => hu t ht.1⟩)
  · exact Or.inr h

theorem large_eq_at_support (E : Finset (Finset I)) (S : Finset I)
    (h : ∀ t, tripleCover E t → t ⊆ S) :
    large E S = large E Finset.univ := by
  funext b
  apply propext
  constructor
  · intro hb t ht
    exact ⟨(hb t ht).1,Finset.subset_univ _⟩
  · intro hb t ht
    have hc := (hb t ht).1
    exact ⟨hc,h _ hc⟩

theorem small_eq_at_support (E : Finset (Finset I)) (S : Finset I)
    (h : ∀ t, tripleCover E t → t ⊆ S) :
    small E S = small E Finset.univ := by
  unfold small
  rw [large_eq_at_support E S h]

theorem acyclic_iff_at_support (E : Finset (Finset I)) (S : Finset I)
    (h : ∀ t, tripleCover E t → t ⊆ S) :
    (column E S).Acyclic ↔ (column E Finset.univ).Acyclic := by
  have gen (F G F' G' : Finset (Triple I) → Prop)
      (fc : ∀ b, F b → ∀ i, F (b.erase i))
      (gc : ∀ b, G b → ∀ i, G (b.erase i))
      (fc' : ∀ b, F' b → ∀ i, F' (b.erase i))
      (gc' : ∀ b, G' b → ∀ i, G' (b.erase i))
      (hf : F=F') (hg : G=G') :
      (relative F G fc gc).Acyclic ↔ (relative F' G' fc' gc').Acyclic := by
    subst F'; subst G'
    rfl
  exact gen _ _ _ _ _ _ _ _ (large_eq_at_support E S h) (small_eq_at_support E S h)

theorem nonacyclic_local_iff (E : Finset (Finset I)) (S : Finset I)
    (hS : S.card = 6) (hES : support E ⊆ S)
    (hI : 3 ≤ Fintype.card I) (edges : ∀ e∈E, e.card=2) (ne : E.Nonempty) :
    ¬(column E S).Acyclic ↔ (S = support E ∧ ¬(column E Finset.univ).Acyclic) := by
  constructor
  · intro h
    obtain ⟨e,hh⟩ := (column_acyclic_or_supported E S hS hES edges ne).resolve_left h
    exact ⟨e.symm,fun hg => h ((acyclic_iff_at_support E S hh).mpr hg)⟩
  · rintro ⟨rfl,h⟩ hl
    have hh := ((global_acyclic_or_supported E hI edges ne).resolve_left h).2
    exact h ((acyclic_iff_at_support E _ hh).mp hl)

end KneserIntegral.KneserColumn
#print axioms KneserIntegral.KneserColumn.column_acyclic_or_supported
#print axioms KneserIntegral.KneserColumn.global_acyclic_or_supported

#print axioms KneserIntegral.KneserColumn.nonacyclic_local_iff
