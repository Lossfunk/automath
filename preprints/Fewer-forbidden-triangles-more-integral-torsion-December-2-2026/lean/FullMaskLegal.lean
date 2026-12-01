import FullMaskTransport

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

namespace FullCycle
open BitFaces TriangleCycle

def legalFor (src dst : ℕ → ℕ) (f : Finset ℕ) : Prop :=
  ∀ a ∈ f, ∀ b ∈ f, src a=src b ∨ dst a=dst b → a=b

def globalLegal (f : Finset ℕ) : Prop := legalFor globalSrc globalDst f

def localLegal (f : Finset ℕ) : Prop := legalFor TriangleLocal.src TriangleLocal.dst f

theorem pairwise_iff_set (a b : ℕ → ℕ) (l : List ℕ) (h : l.Nodup) :
    l.Pairwise (fun i j => a i≠a j ∧ b i≠b j) ↔ legalFor a b l.toFinset := by
  induction l with
  | nil => simp [legalFor]
  | cons x l ih =>
    change (x::l).Pairwise (· ≠ ·) at h
    rw [List.pairwise_cons] at h ⊢
    rw [ih h.2]
    constructor
    · rintro ⟨h₁,h₂⟩
      intro i hi j hj hs
      simp only [List.mem_toFinset,List.mem_cons] at hi hj
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · rfl
      · exact (hs.elim (h₁ j hj).1 (h₁ j hj).2).elim
      · exact (hs.elim (fun he => (h₁ i hi).1 he.symm) (fun he => (h₁ i hi).2 he.symm)).elim
      · exact h₂ i (List.mem_toFinset.mpr hi) j (List.mem_toFinset.mpr hj) hs
    · intro hh
      constructor
      · intro i hi
        have hne : x≠i := h.1 i hi
        refine ⟨fun he => hne (hh x (by simp) i (by simp [hi]) (.inl he)),
          fun he => hne (hh x (by simp) i (by simp [hi]) (.inr he))⟩
      · intro i hi j hj hs
        exact hh i (by simp [List.mem_toFinset.mp hi]) j (by simp [List.mem_toFinset.mp hj]) hs

theorem distinctEnds_spec (l : List ℕ) :
    TriangleLocal.distinctEnds l=true ↔
      l.Pairwise (fun a b => TriangleLocal.src a≠TriangleLocal.src b ∧
        TriangleLocal.dst a≠TriangleLocal.dst b) := by
  induction l with
  | nil => simp [TriangleLocal.distinctEnds]
  | cons e l ih =>
    simp [TriangleLocal.distinctEnds,List.pairwise_cons,Bool.and_eq_true,List.all_eq_true,ih]

theorem local_bool_iff (q : ℕ) : TriangleLocal.distinctEnds (TriangleLocal.arBits q)=true ↔
    localLegal (decode 12 q) := by
  have hn : (TriangleLocal.arBits q).Nodup := List.Nodup.filter _ List.nodup_range
  rw [distinctEnds_spec,pairwise_iff_set _ _ _ hn]
  exact iff_of_eq (congrArg localLegal (BitFaces.listed 12 q))

theorem ends_transport : ∀ t ∈ allMasks,
    ((List.range 12).all (fun i =>
      (List.range 12).all (fun j =>
        decide ((globalSrc (localMap t i)=globalSrc (localMap t j) ↔
          TriangleLocal.src i=TriangleLocal.src j) ∧
         (globalDst (localMap t i)=globalDst (localMap t j) ↔
          TriangleLocal.dst i=TriangleLocal.dst j))))) = true := by
  exact TriangleLocal.all_check (by decide +kernel)

theorem legal_map (t : ℕ) (ht : t ∈ allMasks) (q : Finset ℕ) (hq : q ⊆ Finset.range 12) :
    globalLegal (q.image (localMap t)) ↔ localLegal q := by
  have hn : ((List.range 12).map (localMap t)).Nodup := by
    rw [ordered_complement t ht]
    exact List.Nodup.filter _ List.nodup_range
  have hi := BitFaces.list_inj_on hn
  have eq (i j : ℕ) (hi' : i ∈ q) (hj' : j ∈ q) :
      (globalSrc (localMap t i)=globalSrc (localMap t j) ↔
          TriangleLocal.src i=TriangleLocal.src j) ∧
      (globalDst (localMap t i)=globalDst (localMap t j) ↔
          TriangleLocal.dst i=TriangleLocal.dst j) :=
    TriangleLocal.all_check ((List.all_eq_true.mp (ends_transport t ht)) i
      (by simpa using hq hi')) j (by simpa using hq hj')
  constructor
  · intro h i hi' j hj' he
    have hc := h (localMap t i) (Finset.mem_image.mpr ⟨i,hi',rfl⟩)
      (localMap t j) (Finset.mem_image.mpr ⟨j,hj',rfl⟩)
      (he.elim (fun h => .inl ((eq i j hi' hj').1.mpr h)) (fun h => .inr ((eq i j hi' hj').2.mpr h)))
    exact hi i j (Finset.mem_range.mp (hq hi')) (Finset.mem_range.mp (hq hj')) hc
  · intro h a ha b hb he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg (localMap t) (h i hi j hj (he.elim
      (fun h => .inl ((eq i j hi hj).1.mp h))
      (fun h => .inr ((eq i j hi hj).2.mp h))))

end FullCycle
#print axioms FullCycle.local_bool_iff
#print axioms FullCycle.legal_map
