import FullMaskLegal

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

namespace FullCycle
open BitFaces TriangleCycle

def semanticFace (k s : ℕ) : Prop :=
  s<2^42 ∧ globalLegal (decode 42 s) ∧ (decode 42 s).card=3+k ∧
    ∃ t ∈ allMasks, decode 42 t ⊆ decode 42 s

theorem selected_legal_pair :
    ∀ t ∈ allMasks,(globalArcs t).Pairwise (fun i j => globalSrc i≠globalSrc j ∧ globalDst i≠globalDst j) :=
  TriangleLocal.all_check (by decide +kernel)

theorem selected_legal (t : ℕ) (ht : t ∈ allMasks) : globalLegal (decode 42 t) := by
  rw [← BitFaces.listed]
  exact (pairwise_iff_set _ _ _ (List.Nodup.filter _ List.nodup_range)).mp (selected_legal_pair t ht)

theorem selected_card (t : ℕ) (ht : t ∈ allMasks) : (decode 42 t).card=3 := by
  rw [← BitFaces.listed]
  rw [List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  exact (check_masks t ht).2.1

theorem in_support_iff_src (t x : ℕ) :
    x ∈ support t ↔ ∃ a ∈ decode 42 t, globalSrc a=x := by
  rw [← BitFaces.listed]
  simp [support,globalArcs,List.mem_map]

theorem in_support_iff_dst (t x : ℕ) (ht : t ∈ allMasks) :
    x ∈ support t ↔ ∃ a ∈ decode 42 t, globalDst a=x := by
  have h₀ := (check_masks t ht).2.2.2.1
  have h₁ := (check_masks t ht).2.2.2.2
  rw [← BitFaces.listed]
  constructor
  · intro h
    have hx := List.all_eq_true.mp h₁ x h
    have hx' : x ∈ (globalArcs t).map globalDst := List.contains_iff_mem.mp hx
    simpa [globalArcs,List.mem_map] using hx'
  · intro h
    have hx : x ∈ (globalArcs t).map globalDst := by simpa [globalArcs,List.mem_map] using h
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h₀ x hx)

theorem no_touch_of_new (t : ℕ) (ht : t ∈ allMasks) (s : Finset ℕ)
    (hsub : decode 42 t ⊆ s) (hl : globalLegal s) {i : ℕ}
    (hi : i ∈ s \ decode 42 t) :
    globalSrc i ∉ support t ∧ globalDst i ∉ support t := by
  obtain ⟨his,hin⟩ := Finset.mem_sdiff.mp hi
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := (in_support_iff_src t _).mp h
    exact hin ((hl a (hsub ha) i his (.inl eq)) ▸ ha)
  · intro h
    obtain ⟨a,ha,eq⟩ := (in_support_iff_dst t _ ht).mp h
    exact hin ((hl a (hsub ha) i his (.inr eq)) ▸ ha)

theorem index_outside (t : ℕ) (ht : t ∈ allMasks) {i : ℕ} (hi : i<12) :
    globalSrc (localMap t i) ∉ support t ∧ globalDst (localMap t i) ∉ support t := by
  have h₀ : localMap t i ∈ (List.range 12).map (localMap t) :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  rw [ordered_complement t ht] at h₀
  have hx := (List.mem_filter.mp h₀).2
  simpa [Bool.and_eq_true,List.contains_iff_mem] using hx

theorem outside_image_disjoint (t : ℕ) (ht : t ∈ allMasks) (l : Finset ℕ)
    (hl : l ⊆ Finset.range 12) :
    Disjoint (decode 42 t) (l.image (localMap t)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
  exact (index_outside t ht (Finset.mem_range.mp (hl hi))).1
    ((in_support_iff_src t _).mpr ⟨_,ha,rfl⟩)

theorem legal_union_mapped (t : ℕ) (ht : t ∈ allMasks) (l : Finset ℕ)
    (hl : l ⊆ Finset.range 12) (hll : localLegal l) :
    globalLegal (decode 42 t ∪ l.image (localMap t)) := by
  intro a ha b hb h
  have tl := selected_legal t ht
  have rl := (legal_map t ht l hl).mpr hll
  have unlike (a b : ℕ) (ha : a ∈ decode 42 t) (hb : b ∈ l.image (localMap t)) :
      ¬(globalSrc a=globalSrc b ∨ globalDst a=globalDst b) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    have hf := index_outside t ht (Finset.mem_range.mp (hl hi))
    rintro (e|e)
    · exact hf.1 ((in_support_iff_src t _).mpr ⟨a,ha,e⟩)
    · exact hf.2 ((in_support_iff_dst t _ ht).mpr ⟨a,ha,e⟩)
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact tl a ha b hb h
  · exact (unlike a b ha hb h).elim
  · exact (unlike b a hb ha (h.elim (fun h => .inl h.symm) (fun h => .inr h.symm))).elim
  · exact rl a ha b hb h

theorem count_image_mapped (t : ℕ) (ht : t ∈ allMasks) (l : Finset ℕ)
    (hl : l ⊆ Finset.range 12) : (l.image (localMap t)).card=l.card := by
  apply Finset.card_image_of_injOn
  have hn : ((List.range 12).map (localMap t)).Nodup := by
    rw [ordered_complement t ht]
    exact List.Nodup.filter _ List.nodup_range
  intro a ha b hb he
  exact BitFaces.list_inj_on hn a b (Finset.mem_range.mp (hl ha)) (Finset.mem_range.mp (hl hb)) he

theorem ext_bounded (t : ℕ) (ht : t ∈ allMasks) (q : ℕ) : extMask t q <2^42 := by
  apply Nat.or_lt_two_pow (check_masks t ht).2.2.1
  rw [embed_powSum]
  have hn : (TriangleLocal.arBits q).Nodup := List.Nodup.filter _ List.nodup_range
  have hb : ∀ i ∈ TriangleLocal.arBits q,i<12 := by
    intro i h
    exact List.mem_range.mp (List.mem_filter.mp h).1
  apply powSum_bounded _ (image_distinct t ht _ hn hb)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact image_bounded t ht j (hb j hj)

theorem pick_residual (t : ℕ) (ht : t ∈ allMasks) (s : ℕ)
    (hsub : decode 42 t ⊆ decode 42 s) (hlegal : globalLegal (decode 42 s)) :
    ∃ l : Finset ℕ, l ⊆ Finset.range 12 ∧
      l.image (localMap t) = decode 42 s \ decode 42 t := by
  let l := (Finset.range 12).filter (fun i => localMap t i ∈ decode 42 s)
  refine ⟨l,Finset.filter_subset ..,?_⟩
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_sdiff.mpr ⟨hb,fun ht' => ?_⟩
    exact (index_outside t ht (Finset.mem_range.mp ha)).1
      ((in_support_iff_src t _).mpr ⟨_,ht',rfl⟩)
  · intro hi
    have h := no_touch_of_new t ht _ hsub hlegal hi
    have hr : i ∈ outsideIndices t := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1),?_⟩
      simp only [Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (fun x => h.1 (List.contains_iff_mem.mp x)),
        Bool.eq_false_iff.mpr (fun x => h.2 (List.contains_iff_mem.mp x))⟩
    rw [← ordered_complement t ht] at hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (List.mem_range.mp hj),(Finset.mem_sdiff.mp hi).1⟩,rfl⟩

/-- Exact equivalence of the mask atlas to the actual loopless matching face family,
for arbitrary degree. No restricted search enumeration is assumed for the ambient board. -/
theorem semantic_atlas (k s : ℕ) :
    semanticFace k s ↔
      ∃ t ∈ allMasks, ∃ q : ℕ, q<2^12 ∧ localLegal (decode 12 q) ∧
        (decode 12 q).card=k ∧ s=extMask t q := by
  constructor
  · rintro ⟨hs,hlegal,hcard,t,ht,hsub⟩
    obtain ⟨l,hb,hel⟩ := pick_residual t ht s hsub hlegal
    let q := encode 12 l
    have hq : decode 12 q=l := decode_encode 12 l hb
    have hc : l.card=k := by
      have h₁ := Finset.card_sdiff_add_card_eq_card hsub
      rw [← hel,count_image_mapped t ht l hb,selected_card t ht,hcard] at h₁
      omega
    have hqLegal : localLegal l := (legal_map t ht l hb).mp <| by
      rw [hel]
      intro x hx y hy
      exact hlegal _ (Finset.mem_sdiff.mp hx).1 _ (Finset.mem_sdiff.mp hy).1
    refine ⟨t,ht,q,encode_lt ..,by rwa [hq],by rwa [hq],?_⟩
    apply bounded_eq_of_decode hs (ext_bounded t ht q)
    rw [decode_extension t q ht,hq,hel,Finset.union_sdiff_of_subset hsub]
  · rintro ⟨t,ht,q,hq,hlegal,hc,rfl⟩
    have hsub : decode 12 q ⊆ Finset.range 12 := Finset.filter_subset ..
    refine ⟨ext_bounded t ht q,?_ ,?_ , t,ht,?_⟩
    · rw [decode_extension t q ht]
      exact legal_union_mapped t ht _ hsub hlegal
    · rw [decode_extension t q ht,Finset.card_union_of_disjoint
        (outside_image_disjoint t ht _ hsub), selected_card t ht,
        count_image_mapped t ht _ hsub,hc]
    · rw [decode_extension t q ht]
      exact Finset.subset_union_left

end FullCycle
#print axioms FullCycle.semantic_atlas
