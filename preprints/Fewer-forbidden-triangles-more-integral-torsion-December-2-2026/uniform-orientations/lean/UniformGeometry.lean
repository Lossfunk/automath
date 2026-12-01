import ExactFullGeometry
import CompressionChecked
import UniformComplex

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

noncomputable section
namespace ExactFull
open TriangleCertified TriangleLocal TriangleCycle UniformRestriction
open BitFaces
attribute [local irreducible] masks identify compressedFast

variable (F : List ℕ) (hF : ∀ t ∈ F, t ∈ board.masks)
variable (allC : ∀ j ∈ board.positions, coreCheck board compressedFast j = true)

def keep (F : List ℕ) (s : ℕ) : Bool := Board.fastKeep s F
def coord (F : List ℕ) (q : ℕ) : Bool := F.contains (board.block (q/4))

theorem block_mem (j : ℕ) (hj : j ∈ board.positions) : board.block j ∈ board.masks := by
  unfold Board.block
  rw [getElem!_pos board.masks j (List.mem_range.mp hj)]
  exact List.getElem_mem _

include hF in
theorem keep_iff (s : ℕ) : keep F s = true ↔ ∃ t ∈ F, decode 42 t ⊆ decode 42 s := by
  simp only [keep,Board.fastKeep,List.any_eq_true,beq_iff_eq]
  exact ⟨fun ⟨t,ht,hs⟩ => ⟨t,ht,(submask_iff (maskBounded t (hF t ht))).mp hs⟩,
    fun ⟨t,ht,hs⟩ => ⟨t,ht,(submask_iff (maskBounded t (hF t ht))).mpr hs⟩⟩

theorem present_residual {t s : ℕ} (ht : t ∈ board.masks)
    (hs : FullCycle.semanticFace 2 s) (hts : decode 42 t ⊆ decode 42 s) :
    ∃ q ∈ cells2, s = extMask t q := by
  have ht' := toStandardMasks t ht
  obtain ⟨l,hb,hel⟩ := FullCycle.pick_residual t ht' s hts hs.2.1
  let q := encode 12 l
  have hq : decode 12 q=l := decode_encode 12 l hb
  have hc := Finset.card_sdiff_add_card_eq_card hts
  rw [← hel,FullCycle.count_image_mapped t ht' l hb, FullCycle.selected_card t ht', hs.2.2.1] at hc
  have hl : FullCycle.localLegal l := (FullCycle.legal_map t ht' l hb).mp <| by
    rw [hel]
    intro x hx y hy
    exact hs.2.1 _ (Finset.mem_sdiff.mp hx).1 _ (Finset.mem_sdiff.mp hy).1
  refine ⟨q,(FullCycle.small2 q).mpr ⟨encode_lt ..,by rwa [hq],by rw [hq]; omega⟩,?_⟩
  apply bounded_eq_of_decode hs.1 (FullCycle.ext_bounded t ht' q)
  rw [FullCycle.decode_extension t q ht',hq,hel,Finset.union_sdiff_of_subset hts]

include allC in
theorem block_owner {j q t : ℕ} (hj : j ∈ board.positions) (hq : q ∈ cells2)
    (ht : t ∈ board.masks) (hsub : decode 42 t ⊆ decode 42 (extMask (board.block j) q)) :
    t = board.block j := by
  have hm : extMask (board.block j) q ∈ a.degree5 :=
    List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
  obtain ⟨w,hw,he⟩ := present_residual ht ((sem5 _).mp hm) hsub
  obtain ⟨i,hin,hit⟩ := List.mem_iff_getElem.mp ht
  have hab : board.block i = t := by
    unfold Board.block
    rwa [getElem!_pos board.masks i hin]
  have ho := (board.local_checks compressedFast allC j hj).1 q hq |>.1
  have hp := (board.local_checks compressedFast allC i (List.mem_range.mpr hin)).1 w hw |>.1
  rw [hab,← he,ho] at hp
  exact hab.symm.trans (congrArg board.block (congrArg Prod.fst hp).symm)

include hF allC in
theorem keep_block {j q : ℕ} (hj : j ∈ board.positions) (hq : q ∈ cells2) :
    keep F (extMask (board.block j) q) = F.contains (board.block j) := by
  apply Bool.eq_iff_iff.mpr
  rw [keep_iff F hF,List.contains_iff_mem]
  constructor
  · rintro ⟨t,ht,hsub⟩
    rwa [← block_owner allC hj hq (hF t ht) hsub]
  · intro ht
    refine ⟨_,ht,?_⟩
    rw [FullCycle.decode_extension _ _ (toStandardMasks _ (block_mem _ hj))]
    exact Finset.subset_union_left

theorem output_subset {s : ℕ} {w : ℕ × ℤ} (hw : w ∈ a.d s) :
    decode 42 w.1 ⊆ decode 42 s := by
  rw [relative_column] at hw
  obtain ⟨⟨i,j⟩,hi,h⟩ := List.mem_filterMap.mp hw
  have hi' : i ∈ globalArcs s := by
    rw [← List.zipIdx_map_fst 0 (globalArcs s)]
    exact List.mem_map.mpr ⟨(i,j),hi,rfl⟩
  change (if FullCycle.remainsForbidden (s ^^^ (1 <<< i)) then
    some (s ^^^ (1 <<< i), if j%2=0 then 1 else -1) else none) = some w at h
  split at h
  · rw [← congrArg Prod.fst (Option.some.inj h),FullCycle.listed_erase s i hi']
    exact Finset.erase_subset _ _
  · contradiction

include hF in
theorem column_monotone (s : ℕ) (x : ℕ × ℤ) (hx : x ∈ a.d s)
    (hxF : keep F x.1 = true) : keep F s = true := by
  obtain ⟨t,ht,hs⟩ := (keep_iff F hF _).mp hxF
  exact (keep_iff F hF _).mpr ⟨t,ht,hs.trans (output_subset hx)⟩

include hF allC in
theorem stable_keep : stable a (keep F) := by
  intro s hs x hx
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_,column_monotone F hF s x hx⟩
  intro hyes
  obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp hs
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj' 
  rw [keep_block F hF allC hj hw,List.contains_iff_mem] at hyes
  have hret (k : ℕ) (z : ℕ × ℤ) (hz : z ∈ a.d k) :
      FullCycle.remainsForbidden z.1=true := by
    rw [relative_column] at hz
    obtain ⟨⟨i,j⟩,hij,he⟩ := List.mem_filterMap.mp hz
    change (if FullCycle.remainsForbidden (k ^^^ (1 <<< i)) then
      some (k ^^^ (1 <<< i), if j%2=0 then 1 else -1) else none) = some z at he
    split at he
    next hf =>
      rw [← congrArg Prod.fst (Option.some.inj he)]
      exact hf
    next => contradiction
  obtain ⟨t,ht,hts⟩ := (FullCycle.retained_exact x.1).mp (hret _ _ hx)
  have hb := block_owner allC hj hw (fromStandardMasks t ht)
    (hts.trans (output_subset hx))
  exact (keep_iff F hF x.1).mpr ⟨t,by rwa [hb],hts⟩

include hF allC in
theorem project_compatible (s : ℕ) (hs : s ∈ a.degree5)
    (x : ℕ × ℤ) (hx : x ∈ a.project s) : keep F s = coord F x.1 := by
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  rw [keep_block F hF allC hj hq]
  change x ∈ board.proj _ at hx
  unfold Board.proj at hx
  rw [(board.local_checks compressedFast allC j hj).1 q hq |>.1] at hx
  obtain ⟨⟨i,b⟩,hm,rfl⟩ := List.mem_map.mp hx
  have hi := TriangleLocal.project_support q hq i b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  have hc : (4*j+i)/4=j := by omega
  simp [coord,hc]

include hF allC in
theorem lift_compatible (s : ℕ) (hs : s ∈ a.compressed)
    (x : ℕ × ℤ) (hx : x ∈ a.basisLift s) : coord F s = keep F x.1 := by
  obtain ⟨hj,hi⟩ := board.mem_coord s hs
  change x ∈ board.up (s/4) (generators (s%4)) at hx
  obtain ⟨⟨q,b⟩,hq,rfl⟩ := List.mem_map.mp hx
  have hi' : s%4 ∈ [0,1,2,3] := by
    have he : s%4=0 ∨ s%4=1 ∨ s%4=2 ∨ s%4=3 := by omega
    simpa using he
  have hq' := TriangleLocal.basis_support _ hi' q b hq
  exact (keep_block F hF allC hj hq').symm

end ExactFull
#print axioms ExactFull.stable_keep
#print axioms ExactFull.project_compatible
#print axioms ExactFull.lift_compatible
