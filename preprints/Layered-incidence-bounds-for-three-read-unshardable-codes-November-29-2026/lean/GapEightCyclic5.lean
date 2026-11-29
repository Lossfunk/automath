import GapEightSmall12
import Mathlib.Algebra.Group.Fin.Basic

open Finset
namespace Unshardable.GapEightFour
variable {n : ℕ} [NeZero n]

def cyInc (v : Fin n) : List (Fin n) := [v,v+1,v+4]
def cyHit (E : Finset (Fin n)) : Finset (Fin n) := E.biUnion (fun x => (cyInc x).toFinset)

def anchorCheck (n : ℕ) [NeZero n] : Bool :=
  (List.range 5).all fun t =>
    (((List.finRange n).filter (fun x => decide (x ≠ 0))).sublistsLen t).all fun P =>
      decide (3 * (t+1) + 2 ≤ 2 * ((0 :: P).flatMap cyInc).dedup.length)

theorem anchor_sound (h : anchorCheck n = true)
    (E : Finset (Fin n)) (hE : E.card ≤ 5) (h0 : 0 ∈ E) :
    3 * E.card + 2 ≤ 2 * (cyHit E).card := by
  let Q := E.erase 0
  let P := Q.sort (· ≤ ·)
  have hP : P.toFinset = Q := Finset.sort_toFinset _ _
  have hlen : P.length = Q.card := Finset.length_sort _
  have hsort : P.Sorted (· ≤ ·) := Q.sort_sorted _
  have hn : P.Nodup := Q.sort_nodup _
  have hcard : Q.card + 1 = E.card := by
    have hd := Finset.card_erase_of_mem h0
    have hh := Finset.card_pos.mpr ⟨0,h0⟩
    change Q.card = E.card-1 at hd
    omega
  let L := (List.finRange n).filter (fun x => decide (x ≠ 0))
  have hperm : List.Subperm P L := List.subperm_of_subset hn (fun i hi => by
    have hii : i ∈ Q := by simpa [← hP] using hi
    have hc := (Finset.mem_erase.mp hii).1
    simpa [L] using hc)
  have hs := List.sublist_of_subperm_of_sorted hperm hsort
    ((List.pairwise_le_finRange n).sublist List.filter_sublist)
  have ht := List.all_eq_true.mp h Q.card (List.mem_range.mpr (by omega))
  have hC := of_decide_eq_true
    (List.all_eq_true.mp ht P (List.mem_sublistsLen.mpr ⟨hs,hlen⟩))
  have hp0 : (0 :: P).toFinset = E := by simp [hP, Q, h0]
  have hU : (((0 :: P).flatMap cyInc).dedup).toFinset = cyHit E := by
    apply Finset.ext
    intro x
    simp only [List.mem_toFinset,List.mem_dedup,List.mem_flatMap,cyHit,Finset.mem_biUnion,← hp0]
  rw [← hU,List.toFinset_card_of_nodup (List.nodup_dedup _)]
  simpa only [hcard] using hC

def rotate (r : Fin n) : Fin n ↪ Fin n := ⟨fun x => x+r,fun _ _ => add_right_cancel⟩

theorem cyHit_rotate (E : Finset (Fin n)) (r : Fin n) :
    cyHit (E.map (rotate r)) = (cyHit E).map (rotate r) := by
  have heq (x : Fin n) :
      (cyInc ((rotate r) x)).toFinset = (cyInc x).toFinset.map (rotate r) := by
    apply Finset.ext
    intro y
    simp [rotate,cyInc,add_assoc,add_left_comm,add_comm,Finset.mem_map,eq_comm]
  apply Finset.ext
  intro y
  constructor
  · intro hy
    obtain ⟨v,hv,hyv⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
    rw [heq] at hyv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hyv
    exact Finset.mem_map.mpr ⟨z,Finset.mem_biUnion.mpr ⟨w,hw,hz⟩,rfl⟩
  · intro hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨w,hw,hzw⟩ := Finset.mem_biUnion.mp hz
    refine Finset.mem_biUnion.mpr ⟨rotate r w,Finset.mem_map.mpr ⟨w,hw,rfl⟩,?_⟩
    rw [heq]
    exact Finset.mem_map.mpr ⟨z,hzw,rfl⟩

theorem cy_nonempty (h : anchorCheck n = true)
    (E : Finset (Fin n)) (hE : E.card ≤ 5) (hn : E.Nonempty) :
    3 * E.card + 2 ≤ 2 * (cyHit E).card := by
  obtain ⟨x,hx⟩ := hn
  have hh : (0 : Fin n) ∈ E.map (rotate (-x)) := by
    refine Finset.mem_map.mpr ⟨x,hx,?_⟩
    simp [rotate]
  have H := anchor_sound h (E.map (rotate (-x))) (by simpa using hE) hh
  simpa only [Finset.card_map,cyHit_rotate] using H

#print axioms cy_nonempty

def cySupport (i : Fin n) : Finset (Fin n) := {i,i-1,i-4}

theorem cySupport_size (i : Fin n) : (cySupport i).card ≤ 3 := by
  unfold cySupport
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)

theorem mem_cySupport {E : Finset (Fin n)} {i : Fin n} :
    i ∈ cyHit E ↔ ∃ v ∈ E, v ∈ cySupport i := by
  simp only [cyHit, Finset.mem_biUnion, List.mem_toFinset, cyInc, List.mem_cons,
    List.not_mem_nil, or_false, cySupport, Finset.mem_insert, Finset.mem_singleton]
  exact exists_congr (fun v => and_congr_right (fun _ => by
    rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq]
    simp only [eq_comm]))

theorem cyCover (h : anchorCheck n = true) (E : Finset (Fin n)) (hE : E.card ≤ 5) :
    3 * E.card ≤ 2 * (cyHit E).card := by
  by_cases hn : E.Nonempty
  · have H := cy_nonempty h E hE hn
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

def cyFull (h : anchorCheck n = true) : Layout (Fin n) (Fin n) where
  support := cySupport
  support_size := cySupport_size
  pivot := id
  pivot_inj := fun _ _ h => h
  pivot_mem := by intro i; simp [cySupport]
  cover := by
    intro E hE
    have he : cyHit E = affected cySupport E := by
      ext i
      exact mem_cySupport.trans (mem_affected _ _ _).symm
    rw [← he]
    exact cyCover h E hE

def cyDrop (h : anchorCheck n = true) :
    Layout {i : Fin n // i ≠ 0} (Fin n) where
  support := fun i => cySupport i.val
  support_size := fun i => cySupport_size i.val
  pivot := Subtype.val
  pivot_inj := Subtype.val_injective
  pivot_mem := by intro i; simp [cySupport]
  cover := by
    intro E hE
    let ev : {i : Fin n // i ≠ 0} ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
    have he : (affected (fun i : {i : Fin n // i ≠ 0} => cySupport i.val) E).map ev =
        (cyHit E).erase 0 := by
      apply Finset.ext
      intro i
      rw [Finset.mem_map,Finset.mem_erase]
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨j.property,mem_cySupport.mpr ((mem_affected (fun w : {i : Fin n // i ≠ 0} => cySupport w.val) E j).mp hj)⟩
      · rintro ⟨hi,hj⟩
        exact ⟨⟨i,hi⟩,(mem_affected _ _ _).mpr (mem_cySupport.mp hj),rfl⟩
    have hcard := congrArg Finset.card he
    rw [Finset.card_map] at hcard
    change 3 * E.card ≤ 2 * (affected (fun i : {i : Fin n // i ≠ 0} => cySupport i.val) E).card
    rw [hcard]
    by_cases hn : E.Nonempty
    · have H := cy_nonempty h E hE hn
      have hl : (cyHit E).card ≤ ((cyHit E).erase 0).card + 1 := by
        by_cases h0 : (0 : Fin n) ∈ cyHit E
        · rw [Finset.card_erase_of_mem h0]
          omega
        · rw [Finset.erase_eq_of_not_mem h0]
          omega
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

def cyFullSized (h : anchorCheck n = true) : SizedLayout n n :=
  ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,by simp,by simp,cyFull h⟩

def cyDropSized (h : anchorCheck n = true) : SizedLayout (n-1) n := by
  have he : Fintype.card {x : Fin n // x = 0} = 1 := by
    exact Fintype.card_unique
  have hn : Fintype.card {x : Fin n // x ≠ 0} = n-1 := by
    have H := Fintype.card_subtype_compl (fun x : Fin n => x = 0)
    simpa [he] using H
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,hn,by simp,cyDrop h⟩

def sumSized {k n k' n' : ℕ} (L : SizedLayout k n) (R : SizedLayout k' n') :
    SizedLayout (k+k') (n+n') := by
  letI := L.finM
  letI := L.finV
  letI := L.decM
  letI := L.decV
  letI := R.finM
  letI := R.finV
  letI := R.decM
  letI := R.decV
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,by simp [L.dim,R.dim],
    by simp [L.len,R.len],append L.core R.core⟩

#print axioms cyDropSized
end Unshardable.GapEightFour
