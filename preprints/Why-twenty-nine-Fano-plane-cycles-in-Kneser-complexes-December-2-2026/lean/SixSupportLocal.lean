import SixSupport

namespace KneserIntegral.SixSupport
variable {I : Type*} [DecidableEq I] (E : Finset (Finset I))

def tripleIn (S t : Finset I) : Prop := tripleCover E t ∧ t ⊆ S

theorem local_small_cover_cone {S : Finset I} (hS : 3 ≤ S.card)
    (hES : support E ⊆ S) (edges : ∀ e∈E, e.card=2) (ne : E.Nonempty)
    {s : Finset I} (hs : covers E s) (hsmall : s.card≤2) :
    ∃ a, tripleIn E S a ∧ ∀ t, tripleIn E S t → (a∩t).Nonempty := by
  let u := s ∩ support E
  have hu := cover_support E hs
  have huS : u ⊆ S := Finset.inter_subset_right.trans hES
  have huc : u.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hsmall
  obtain ⟨e,he⟩ := ne
  have heS : e ⊆ S := (edge_subset_support E he).trans hES
  have hi : 0 < (u∩e).card := Finset.card_pos.mpr (by simpa [Finset.inter_comm] using hu e he)
  have hcu : (u∪e).card≤3 := by
    have h := Finset.card_union_add_card_inter u e
    have he' := edges e he
    omega
  obtain ⟨a,ha,haS,hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.union_subset huS heS) hcu hS
  have hea : e⊆a := (Finset.subset_union_right : e⊆u∪e).trans ha
  refine ⟨a,⟨⟨hcard,cover_mono E hu (Finset.subset_union_left.trans ha)⟩,haS⟩,?_⟩
  intro t ht
  obtain ⟨v,hv⟩ := ht.1.2 e he
  exact ⟨v,Finset.mem_inter.mpr ⟨hea (Finset.mem_inter.mp hv).1,(Finset.mem_inter.mp hv).2⟩⟩

theorem local_interaction_trichotomy {S : Finset I} (hS : S.card = 6)
    (hES : support E ⊆ S) (edges : ∀ e∈E, e.card=2) (ne : E.Nonempty) :
    (∀ a b, tripleIn E S a → tripleIn E S b → (a∩b).Nonempty) ∨
      (∃ a, tripleIn E S a ∧ ∀ t, tripleIn E S t → (a∩t).Nonempty) ∨
      (support E = S ∧ ∀ t, tripleCover E t → t⊆S) := by
  classical
  by_cases h : ∀ a b, tripleIn E S a → tripleIn E S b → (a∩b).Nonempty
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨a,b,ha,hb,hd⟩ := h
    by_cases hs : ∃ s, covers E s ∧ s.card≤2
    · obtain ⟨s,hcs,hct⟩ := hs
      exact Or.inl (local_small_cover_cone E (by omega) hES edges ne hcs hct)
    · right
      have hsm : ∀ s, covers E s → ¬ s.card≤2 := fun s hs' hn => hs ⟨s,hs',hn⟩
      obtain ⟨_,hcard,hh⟩ := disjoint_cover_localize E ha.1 hb.1
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hd)) edges hsm
      exact ⟨Finset.eq_of_subset_of_card_le hES (by omega),fun t ht => (hh t ht).trans hES⟩

end KneserIntegral.SixSupport
#print axioms KneserIntegral.SixSupport.local_interaction_trichotomy
