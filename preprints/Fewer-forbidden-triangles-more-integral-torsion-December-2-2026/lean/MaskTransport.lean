import TripleAtlas
import BitFaces
import DirectedFace

noncomputable section

namespace BitFaces

theorem listed (n s : ℕ) :
    ((List.range n).filter (fun i => s.testBit i)).toFinset = decode n s := by
  ext i
  simp [decode]

theorem decode_powers (n : ℕ) (ls : List ℕ) (hl : ls.Nodup) (hn : ∀ k ∈ ls,k<n) :
    decode n (powSum ls) = ls.toFinset := by
  ext i
  simp only [decode,Finset.mem_filter,Finset.mem_range,powSum_bits ls hl i,List.mem_toFinset]
  exact ⟨fun h => h.2,fun h => ⟨hn i h,h⟩⟩

theorem list_inj_on {f : ℕ→ℕ} {N : ℕ}
    (hd : ((List.range N).map f).Nodup) :
    ∀ i j, i<N → j<N → f i=f j → i=j := by
  intro i j hi hj h
  by_contra ne
  have hw := List.pairwise_iff_getElem.mp hd
  rcases lt_or_gt_of_ne ne with lt|lt
  · have h₀ := hw i j (by simpa using hi) (by simpa using hj) lt
    exact h₀ (by simpa using h)
  · have h₀ := hw j i (by simpa using hj) (by simpa using hi) lt
    exact h₀ (by simpa using h.symm)

end BitFaces

namespace TripleCycle
open BitFaces TriangleCycle

def localMap (t j : ℕ) : ℕ := arcIndex (remains t)[TriangleLocal.src j]! (remains t)[TriangleLocal.dst j]!

def outsideIndices (t : ℕ) : List ℕ :=
  (List.range 42).filter (fun i => !(support t).contains (globalSrc i) &&
    !(support t).contains (globalDst i))

theorem check_masks : ∀ t ∈ allMasks,
    (List.range 12).map (localMap t) = outsideIndices t ∧
    (globalArcs t).length=3 ∧ t<2^42 ∧
    ((globalArcs t).map globalDst).all (fun a => (support t).contains a)=true ∧
    (support t).all (fun a => ((globalArcs t).map globalDst).contains a)=true := by
  refine TriangleLocal.all_check ?_
  decide +kernel

theorem ordered_complement (t : ℕ) (ht : t ∈ allMasks) :
    (List.range 12).map (localMap t) = outsideIndices t := (check_masks t ht).1

theorem image_distinct (t : ℕ) (ht : t ∈ allMasks) (ls : List ℕ)
    (hl : ls.Nodup) (hb : ∀ i ∈ ls,i<12) :
    (ls.map (localMap t)).Nodup := by
  apply List.pairwise_map.mpr
  have hn : ((List.range 12).map (localMap t)).Nodup := by
    rw [ordered_complement t ht]
    exact List.Nodup.filter _ List.nodup_range
  have hi := BitFaces.list_inj_on hn
  induction hl with
  | nil => exact .nil
  | cons h hd ih =>
    apply List.Pairwise.cons
    · intro i hi' eq
      have he := hi _ _ (hb _ (by simp)) (hb _ (by simp [hi'])) eq
      exact h i hi' he
    · exact ih (fun j hj => hb j (by simp [hj]))

theorem image_bounded (t : ℕ) (ht : t ∈ allMasks) (i : ℕ) (hi : i<12) :
    localMap t i < 42 := by
  have h₁ : localMap t i ∈ (List.range 12).map (localMap t) :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  rw [ordered_complement t ht] at h₁
  exact List.mem_range.mp (List.mem_filter.mp h₁).1

theorem embed_powSum (t q : ℕ) : embed (remains t) q =
    powSum ((TriangleLocal.arBits q).map (localMap t)) := by
  simp [embed,powSum,localMap,List.map_map,Function.comp_def,Nat.shiftLeft_eq]

theorem decode_embedded (t q : ℕ) (ht : t ∈ allMasks) :
    decode 42 (embed (remains t) q) = (decode 12 q).image (localMap t) := by
  have hL : TriangleLocal.arBits q = (List.range 12).filter (fun i => q.testBit i) := rfl
  have hn : (TriangleLocal.arBits q).Nodup := by
    rw [hL]
    exact List.Nodup.filter _ List.nodup_range
  have hb : ∀ i ∈ TriangleLocal.arBits q,i<12 := by
    intro i hi
    rw [hL] at hi
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  rw [embed_powSum,BitFaces.decode_powers _ _ (image_distinct _ ht _ hn hb)]
  · ext i
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,← BitFaces.listed,hL]
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact image_bounded t ht j (hb j hj)

theorem decode_extension (t q : ℕ) (ht : t ∈ allMasks) :
    decode 42 (extMask t q) = decode 42 t ∪ (decode 12 q).image (localMap t) := by
  rw [extMask,BitFaces.union,decode_embedded t q ht]

end TripleCycle
#print axioms TripleCycle.ordered_complement
#print axioms TripleCycle.decode_extension
