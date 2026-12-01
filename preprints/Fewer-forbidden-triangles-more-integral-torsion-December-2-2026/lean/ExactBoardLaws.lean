import ExactBoard
import FullTriangleHomologyWitness

namespace TriangleCertified
open TriangleLocal
namespace Board
variable (b : Board)

theorem mem_atlas (qs : List ℕ) (m : ℕ) :
    m∈b.atlas qs ↔ m∈b.masks.flatMap (fun t => qs.map (TriangleCycle.extMask t)) := by
  simp only [atlas,cells,List.mem_flatMap,List.mem_map,positions,List.mem_range,block]
  constructor
  · rintro ⟨j,hj,q,hq,rfl⟩
    rw [getElem!_pos b.masks j hj]
    exact ⟨_,List.getElem_mem _,q,hq,rfl⟩
  · rintro ⟨t,ht,q,hq,rfl⟩
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ht
    exact ⟨j,hj,q,hq,by rw [getElem!_pos b.masks j hj,he]⟩

theorem filtered_keep (hb : ∀ t∈b.masks,t<2^42) (s i : ℕ)
    (hi : i∈TriangleCycle.globalArcs s) :
    fastKeep (s ^^^ (1<<<i)) (b.masks.filter (fun t => t &&& s == t)) =
      fastKeep (s ^^^ (1<<<i)) b.masks := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastKeep,List.any_eq_true,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨t,⟨ht,_⟩,he⟩
    exact ⟨t,ht,he⟩
  · rintro ⟨t,ht,he⟩
    have h := (BitFaces.submask_iff (hb t ht)).mp he
    rw [FullCycle.listed_erase s i hi] at h
    exact ⟨t,⟨ht,(BitFaces.submask_iff (hb t ht)).mpr
      (h.trans (Finset.erase_subset ..))⟩,he⟩

theorem fast_boundary (hb : ∀ t∈b.masks,t<2^42) (s : ℕ) :
    b.fastBd s = ((TriangleCycle.globalArcs s).zipIdx).filterMap (fun (i,j) =>
      let d := s ^^^ (1<<<i)
      if fastKeep d b.masks then some (d,if j%2=0 then 1 else -1) else none) := by
  unfold fastBd
  apply List.filterMap_congr
  intro p hp
  obtain ⟨i,j⟩ := p
  have hi : i ∈ TriangleCycle.globalArcs s := by
    rw [← List.zipIdx_map_fst 0 (TriangleCycle.globalArcs s)]
    exact List.mem_map.mpr ⟨(i,j),hp,rfl⟩
  dsimp only
  rw [b.filtered_keep hb s i hi]

theorem supported_block (qs : List ℕ) (k : ℕ) (hk : k ∈ b.positions)
    (v : TriangleLocal.Chain) (hv : supported qs v) :
    supported (b.atlas qs) (b.up k v) := by
  intro x hx
  unfold up at hx
  obtain ⟨⟨q,a⟩,hh,rfl⟩ := List.mem_map.mp hx
  exact List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨q,hv (q,a) hh,rfl⟩⟩

theorem scale_supported {xs : List ℕ} {c : TriangleLocal.Chain} (h : supported xs c)
    (k : ℤ) : supported xs (scale k c) := by
  intro x hx
  obtain ⟨⟨j,a⟩,hh,rfl⟩ := List.mem_map.mp hx
  exact h (j,a) hh

end Board
end TriangleCertified
