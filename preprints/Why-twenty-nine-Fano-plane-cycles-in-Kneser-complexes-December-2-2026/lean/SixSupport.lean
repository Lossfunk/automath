import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Prod
import Mathlib.Data.Fintype.Card

namespace KneserIntegral.SixSupport
variable {I : Type*} [DecidableEq I]
variable (E : Finset (Finset I))

def covers (s : Finset I) : Prop := ∀ e∈E, (e ∩ s).Nonempty

def support : Finset I := E.biUnion id

def tripleCover (s : Finset I) : Prop := s.card=3 ∧ covers E s

def universal (s : Finset I) : Prop :=
  tripleCover E s ∧ ∀ t, tripleCover E t → (s∩t).Nonempty

theorem edge_subset_support {e : Finset I} (h : e∈E) : e⊆support E := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨e,h,hv⟩

theorem cover_mono {s t : Finset I} (hs : covers E s) (h : s⊆t) : covers E t := by
  intro e he
  obtain ⟨v,hv⟩ := hs e he
  exact ⟨v,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,h (Finset.mem_inter.mp hv).2⟩⟩

theorem cover_support {s : Finset I} (hs : covers E s) : covers E (s∩support E) := by
  intro e he
  obtain ⟨v,hv⟩ := hs e he
  obtain ⟨hve,hvs⟩ := Finset.mem_inter.mp hv
  exact ⟨v,Finset.mem_inter.mpr ⟨hve,Finset.mem_inter.mpr ⟨hvs,edge_subset_support E he hve⟩⟩⟩

theorem erased_cover {s : Finset I} (hs : covers E s) {v : I} (hv : v∉support E) :
    covers E (s.erase v) := by
  apply cover_mono E (cover_support E hs)
  intro w hw
  obtain ⟨hws,hwp⟩ := Finset.mem_inter.mp hw
  exact Finset.mem_erase.mpr ⟨fun he => hv (he ▸ hwp),hws⟩

theorem small_cover_cone [Fintype I] (hI : 3 ≤ Fintype.card I)
    (edges : ∀ e∈E, e.card=2) (ne : E.Nonempty)
    {s : Finset I} (hs : covers E s) (hsmall : s.card≤2) : ∃ a, universal E a := by
  obtain ⟨e,he⟩ := ne
  have hi : 0 < (s∩e).card := Finset.card_pos.mpr (by simpa [Finset.inter_comm] using hs e he)
  have hu : (s∪e).card≤3 := by
    have h := Finset.card_union_add_card_inter s e
    have he' := edges e he
    omega
  obtain ⟨a,ha,_,hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (s∪e)) hu (by simpa using hI)
  have hea : e⊆a := (Finset.subset_union_right : e⊆s∪e).trans ha
  refine ⟨a,⟨hcard,cover_mono E hs (Finset.subset_union_left.trans ha)⟩,?_⟩
  intro t ht
  obtain ⟨v,hv⟩ := ht.2 e he
  exact ⟨v,Finset.mem_inter.mpr ⟨hea (Finset.mem_inter.mp hv).1,(Finset.mem_inter.mp hv).2⟩⟩

theorem support_subset_union {a b : Finset I} (ha : covers E a) (hb : covers E b)
    (hd : Disjoint a b) (edges : ∀ e∈E, e.card=2) :
    support E ⊆ a∪b := by
  intro v hv
  obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨x,hx⟩ := ha e he
  obtain ⟨y,hy⟩ := hb e he
  obtain ⟨hxe,hxa⟩ := Finset.mem_inter.mp hx
  obtain ⟨hye,hyb⟩ := Finset.mem_inter.mp hy
  have hn : x≠y := fun h => (Finset.disjoint_left.mp hd hxa) (h ▸ hyb)
  have hxy : ({x,y} : Finset I) ⊆ e := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|hh
    · exact hxe
    · rw [Finset.mem_singleton.mp hh]; exact hye
  have eq := Finset.eq_of_subset_of_card_le hxy (by rw [edges _ he,Finset.card_insert_of_not_mem (by simpa using hn),Finset.card_singleton])
  change v∈e at hve
  rw [← eq] at hve
  rcases Finset.mem_insert.mp hve with rfl|hy'
  · exact Finset.mem_union.mpr (Or.inl hxa)
  · rw [Finset.mem_singleton.mp hy']
    exact Finset.mem_union.mpr (Or.inr hyb)

theorem disjoint_cover_localize {a b : Finset I} (ha : tripleCover E a) (hb : tripleCover E b)
    (hd : Disjoint a b) (edges : ∀ e∈E, e.card=2)
    (noSmall : ∀ s, covers E s → ¬ s.card≤2) :
    support E = a∪b ∧ (support E).card=6 ∧ ∀ t, tripleCover E t → t⊆support E := by
  have prop (s : Finset I) (h : tripleCover E s) : s⊆support E := by
    intro v hv
    by_contra hn
    have h0 := erased_cover E h.2 hn
    apply noSmall _ h0
    rw [Finset.card_erase_of_mem hv,h.1]
  have eq := Finset.Subset.antisymm (support_subset_union E ha.2 hb.2 hd edges)
    (Finset.union_subset (prop a ha) (prop b hb))
  refine ⟨eq,?_ ,prop⟩
  rw [eq,Finset.card_union_of_disjoint hd,ha.1,hb.1]

/-- In an intersection of the transversal-pair cover, either all triples
intersect, a universal triple cones the intersection, or the literal family
of covering triples lives on the graph's unique six-point support. -/
theorem interaction_trichotomy [Fintype I] (hI : 3≤Fintype.card I)
    (edges : ∀ e∈E, e.card=2) (ne : E.Nonempty) :
    (∀ a b, tripleCover E a → tripleCover E b → (a∩b).Nonempty) ∨
      (∃ a, universal E a) ∨
      ((support E).card=6 ∧ ∀ t, tripleCover E t → t⊆support E) := by
  classical
  by_cases h : ∀ a b, tripleCover E a → tripleCover E b → (a∩b).Nonempty
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨a,b,ha,hb,hd⟩ := h
    by_cases hs : ∃ s, covers E s ∧ s.card≤2
    · obtain ⟨s,hcs,hct⟩ := hs
      exact Or.inl (small_cover_cone E hI edges ne hcs hct)
    · right
      have hsm : ∀ s, covers E s → ¬s.card≤2 := fun s hs' hn => hs ⟨s,hs',hn⟩
      exact (disjoint_cover_localize E ha hb (Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hd)) edges hsm).2

end KneserIntegral.SixSupport
#print axioms KneserIntegral.SixSupport.interaction_trichotomy
