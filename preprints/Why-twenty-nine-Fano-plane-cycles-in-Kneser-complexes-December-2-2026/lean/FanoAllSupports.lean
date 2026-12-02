import FanoSplit29

namespace KneserIntegral.Fano
open Finset SignedFaces SquareZero
open scoped BigOperators
open KneserColumn (Triple)
variable {I : Type*} [DecidableEq I] [Fintype I] [LinearOrder (Triple I)]
local instance (priority := 2000) : DecidableEq (Triple I) := LinearOrder.toDecidableEq
local instance (priority := 2000) : DecidableEq (CubeCycle.Alphabet 7) := LinearOrder.toDecidableEq
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

def labelRange (f : Points ↪ I) : Finset I := (univ : Finset Points).map f

theorem labelRange_card (f : Points ↪ I) : (labelRange f).card=7 := by
  simp [labelRange]

theorem markers_cover :
    (∀ p : Points, ∃ i : Fin 7, p ∈ vertex (i,base i)) ∧
    (∀ p : Points, ∃ i : Fin 7, p ∈ vertex (i,exchanged i)) := by
  decide +kernel

theorem triple_in_range (f : Points ↪ I) (b : Choice) (t : Triple I)
    (ht : t ∈ (marker f b).val) (v : I) (hv : v∈t.val) : v∈labelRange f := by
  obtain ⟨i,e⟩ := mapped_facet f b t ht
  rw [e] at hv
  obtain ⟨u,_,rfl⟩ := mem_map.mp hv
  exact mem_map_of_mem _ (mem_univ u)

theorem marker_label (f : Points ↪ I) (b : Choice) (mark : b=base ∨ b=exchanged)
    (v : I) (hv : v∈labelRange f) :
    ∃ t : Triple I, t ∈ (marker f b).val ∧ v∈t.val := by
  obtain ⟨p,_,rfl⟩ := mem_map.mp hv
  have h : ∃ i : Fin 7, p ∈ vertex (i,b i) := by
    rcases mark with rfl|rfl
    · exact markers_cover.1 p
    · exact markers_cover.2 p
  obtain ⟨i,hi⟩ := h
  let t : Triple I := liftTriple f (CubeCycle.tag 7 b i)
  have ht : t∈(marker f b).val := mem_image_of_mem _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  refine ⟨t,ht,?_⟩
  change f p ∈ (vertex (i,b i)).map f
  exact mem_map_of_mem _ hi

theorem relabelled_range (f : Points ↪ I) (i : Fin 29) :
    labelRange (relabelled f i)=labelRange f := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨p,_,rfl⟩ := mem_map.mp hv
    exact mem_map_of_mem _ (mem_univ (renameEmb i p))
  · rw [labelRange_card,labelRange_card]

theorem row_label (f : Points ↪ I) (j : Fin 30) (v : I) (hv : v∈labelRange f) :
    ∃ t : Triple I, t∈(markRow f j).val ∧ v∈t.val := by
  induction j using Fin.cases with
  | zero => exact marker_label f base (Or.inl rfl) v hv
  | succ i =>
    change ∃ t : Triple I, t∈(marker (relabelled f i) exchanged).val ∧ v∈t.val
    exact marker_label _ _ (Or.inr rfl) v (by rwa [relabelled_range])

theorem cross_zero (f g : Points ↪ I) (n : labelRange f ≠ labelRange g) (j : Fin 30) :
    pairedCycle f (markRow g j)=0 := by
  classical
  rw [pairedCycle_formula]
  apply sum_eq_zero
  intro b _
  apply if_neg
  intro e
  have hs : labelRange g ⊆ labelRange f := by
    intro v hv
    obtain ⟨t,ht,hv'⟩ := row_label g j v hv
    exact triple_in_range f b t (e.symm ▸ ht) v hv'
  exact n (eq_of_subset_of_card_le hs (by rw [labelRange_card,labelRange_card])).symm

theorem write_cross (f g : Points ↪ I) (n : labelRange f ≠ labelRange g) (x : Fin 29→ℤ) :
    read g (write f x)=0 := by
  funext i
  change read g (∑ j, x j • cl f j) i=0
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,read_cl]
  apply sum_eq_zero
  intro j _
  change x j • pairedCycle (relabelled f j) (markRow g (child i))=0
  rw [cross_zero _ _ (by simpa only [relabelled_range] using n),smul_zero]

theorem split_cross (f g : Points ↪ I) (n : labelRange f ≠ labelRange g) (x : Fin 29→ℤ) :
    read g (splitWrite f x)=0 :=
  write_cross f g n _

/-- Arbitrarily many distinct seven-point supports give independent split
summands simultaneously; no rational homology input is used. -/
noncomputable def readAll {T : Type*} [Fintype T] (f : T → Points ↪ I) :
    H6 (I:=I) →ₗ[ℤ] (T → Fin 29 → ℤ) where
  toFun x a := read (f a) x
  map_add' _ _ := by funext a; exact map_add _ _ _
  map_smul' _ _ := by funext a; exact map_smul _ _ _

noncomputable def writeAll {T : Type*} [Fintype T] (f : T → Points ↪ I) :
    (T → Fin 29 → ℤ) →ₗ[ℤ] H6 (I:=I) where
  toFun x := ∑ a, splitWrite (f a) (x a)
  map_add' _ _ := by simp [map_add,sum_add_distrib]
  map_smul' r x := by
    change (∑ a, splitWrite (f a) (r • x a)) = r • (∑ a, splitWrite (f a) (x a))
    rw [smul_sum]
    apply sum_congr rfl
    intro a _
    exact map_smul _ _ _

theorem split_all {T : Type*} [Fintype T] (f : T → Points ↪ I)
    (inj : Function.Injective (fun a => labelRange (f a))) :
    Function.LeftInverse (readAll f) (writeAll f) := by
  classical
  intro x
  funext a
  change read (f a) (∑ b, splitWrite (f b) (x b))=x a
  rw [map_sum,sum_eq_single_of_mem a (mem_univ _)]
  · exact split_rank29 (f a) (x a)
  · intro b _ ne
    exact split_cross _ _ (fun e => ne (inj e)) _

abbrev Seven (I : Type*) [DecidableEq I] := {s : Finset I // s.card=7}
noncomputable instance : Fintype (Seven I) := Fintype.ofFinite _

noncomputable def sevenEmbedding (s : Seven I) : Points ↪ I :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe s.val ▸ s.property)).symm.toEmbedding).trans
    ⟨Subtype.val,Subtype.val_injective⟩

theorem seven_range (s : Seven I) : labelRange (sevenEmbedding s)=s.val := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact ((Fintype.equivFinOfCardEq (Fintype.card_coe s.val ▸ s.property)).symm j).property
  · rw [labelRange_card,s.property]

theorem rank29_each_seven_support :
    Function.LeftInverse (readAll (sevenEmbedding (I:=I))) (writeAll (sevenEmbedding (I:=I))) := by
  apply split_all
  intro a b e
  apply Subtype.ext
  simpa only [seven_range] using e

#print axioms rank29_each_seven_support
end KneserIntegral.Fano
