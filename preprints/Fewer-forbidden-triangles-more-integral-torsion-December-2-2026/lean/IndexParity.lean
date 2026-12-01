import MaskMeaning
import Oriented

namespace TripleCycle
open TriangleCycle

theorem zip_sign_index {E : Type*} [LinearOrder E] (l : List E)
    (h : l.Pairwise (·<·)) (k : ℕ) (x : E) (j : ℕ)
    (hj : (x,j) ∈ l.zipIdx k) :
    j=k+(l.filter (fun y => decide (y<x))).length := by
  induction l generalizing k x j with
  | nil => simp at hj
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    simp only [List.zipIdx_cons,List.mem_cons] at hj
    rcases hj with he | he
    · have hf : l.filter (fun y => decide (y<a))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp [not_lt_of_ge (h.1 y hy).le]
      obtain ⟨rfl,rfl⟩ := Prod.mk_inj.mp he
      simp [hf]
    · have hx : x ∈ l := by
        have hp := List.mem_zipIdx he
        rw [hp.2.2]
        exact List.getElem_mem _
      have hs := ih h.2 (k+1) x j he
      simp only [List.filter_cons,decide_eq_true (h.1 x hx),if_true,List.length_cons]
      omega

theorem geometric_indices (s i j : ℕ) (h : (i,j) ∈ (globalArcs s).zipIdx) :
    j=Saturation.ltCount (BitFaces.decode 42 s) i := by
  have hpos := zip_sign_index _ (simplex_index_order s) 0 _ _ h
  rw [Nat.zero_add] at hpos
  rw [hpos,← BitFaces.listed 42 s]
  change ((globalArcs s).filter (fun y => decide (y<i))).length =
      (((globalArcs s).toFinset).filter (·<i)).card
  have he : ((globalArcs s).filter (fun y => decide (y<i))).toFinset =
      ((globalArcs s).toFinset).filter (·<i) := by
    ext a
    simp
  have hn : ((globalArcs s).filter (fun y => decide (y<i))).Nodup :=
    List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range)
  rw [← he,List.toFinset_card_of_nodup hn]

end TripleCycle
#print axioms TripleCycle.geometric_indices
