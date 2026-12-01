import DirectedGadget

namespace DirectedGadget

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

def outside (u : Triangle X) (s : Finset (Arc X)) : Prop :=
  ∀ e ∈ s, src e ∉ pts u ∧ dst e ∉ pts u

theorem outside_disjoint (u : Triangle X) (s : Finset (Arc X)) (hs : outside u s) :
    Disjoint (edges u) s := by
  rw [Finset.disjoint_left]
  intro f hf hfs
  have hx : BlockSaturation.hasVertex touch bundle f (src f) :=
    (has_vertex ..).mpr (.inl rfl)
  exact (hs f hfs).1 (hit_of_edge u hf hx)

theorem away_of_outside (u : Triangle X) (s : Finset (Arc X)) (hs : outside u s) :
    Saturation.away touch (edges u) s := by
  intro r hr
  obtain ⟨e,he⟩ := Finset.card_pos.mp hr
  obtain ⟨heg,het⟩ := Finset.mem_filter.mp he
  have hu := hit_of_edge u heg ⟨r,rfl,het⟩
  by_contra h
  have hp : 0 < Saturation.load touch s r := Nat.pos_of_ne_zero h
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hp
  obtain ⟨hfg,hft⟩ := Finset.mem_filter.mp hf
  have hs' := hs f hfg
  rcases (has_vertex f (bundle r)).mp ⟨r,rfl,hft⟩ with hh|hh
  · exact hs'.1 (hh ▸ hu)
  · exact hs'.2 (hh ▸ hu)

theorem legal_union_outside (u : Triangle X) (s : Finset (Arc X))
    (hs : legal s) (ho : outside u s) : legal (edges u ∪ s) := by
  have hf : Saturation.saturated touch cap (edges u) := by
    intro r pos
    obtain ⟨e,he⟩ := Finset.card_pos.mp pos
    obtain ⟨he,ht⟩ := Finset.mem_filter.mp he
    exact tri_full u r ⟨e,he,r,rfl,ht⟩
  exact (Saturation.feasible_union_iff touch cap (tri_legal u) hf
    (outside_disjoint u s ho)).mpr ⟨hs,away_of_outside u s ho⟩

theorem unique_residual {u : Triangle X} {s t : Finset (Arc X)}
    (ho : outside u s) (he : t=edges u ∪ s) : t \ edges u = s := by
  subst t
  have hd := outside_disjoint u s ho
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_union]
  constructor
  · rintro ⟨h,nh⟩
    exact h.resolve_left nh
  · intro h
    exact ⟨.inr h,fun he => Finset.disjoint_left.mp hd he h⟩

/-- A face containing a designated triangle is uniquely the triangle joined with a
legal face on the remaining vertices. This holds on any loopless board of this type. -/
theorem directed_face_atlas (u : Triangle X) (t : Finset (Arc X)) :
    (legal t ∧ edges u ⊆ t) ↔
      ∃ s : Finset (Arc X), legal s ∧ outside u s ∧ t=edges u ∪ s := by
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨t \ edges u,
      Saturation.feasible_subset touch cap Finset.sdiff_subset hl,
      fun _ he => residual_outside hu hl he,
      (Finset.union_sdiff_of_subset hu).symm⟩
  · rintro ⟨s,hs,ho,rfl⟩
    exact ⟨legal_union_outside u s hs ho,Finset.subset_union_left⟩

def Arc.embedding (f : X ↪ Y) : Arc X ↪ Arc Y where
  toFun e := ⟨(f (src e),f (dst e)), fun he => e.2 (f.injective he)⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    have hh := congrArg Subtype.val h
    exact Prod.ext (f.injective (congrArg Prod.fst hh)) (f.injective (congrArg Prod.snd hh))

theorem bimap_legal (f : X ↪ Y) (S : Finset (Arc X)) :
    legal (S.map (Arc.embedding f)) ↔ legal S := by
  rw [legal_iff,legal_iff]
  constructor
  · intro h e he g hg hd
    have hu := h (Arc.embedding f e) (Finset.mem_map.mpr ⟨e,he,rfl⟩)
      (Arc.embedding f g) (Finset.mem_map.mpr ⟨g,hg,rfl⟩) (by
        rcases hd with h | h
        · exact .inl (congrArg f h)
        · exact .inr (congrArg f h))
    exact (Arc.embedding f).injective hu
  · intro h e he g hg hh
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hg
    apply congrArg (Arc.embedding f)
    exact h a ha b hb (by 
      rcases hh with h | h
      · exact .inl (f.injective h)
      · exact .inr (f.injective h))

end DirectedGadget
#print axioms DirectedGadget.directed_face_atlas
#print axioms DirectedGadget.bimap_legal
