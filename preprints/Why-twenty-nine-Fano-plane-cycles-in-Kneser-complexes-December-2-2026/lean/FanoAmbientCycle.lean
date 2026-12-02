import FanoPaired
import CubeChain
import RelabelChain

namespace KneserIntegral.Fano
open Finset SignedFaces SquareZero
open KneserColumn (Triple pairwiseMeet)
open scoped BigOperators
variable {I : Type*} [DecidableEq I] [Fintype I] [LinearOrder (Triple I)]
local instance (priority := 2000) : DecidableEq (Triple I) := LinearOrder.toDecidableEq
local instance (priority := 2000) : DecidableEq (CubeCycle.Alphabet 7) := LinearOrder.toDecidableEq

def liftTriple (f : Points ↪ I) (x : CubeCycle.Alphabet 7) : Triple I :=
  ⟨(vertex (ofLex x)).map f,by rw [card_map,vertex_card]⟩

theorem lift_inj (f : Points ↪ I) : Function.Injective (liftTriple f) := by
  intro x y eq
  apply ofLex.injective
  by_contra hn
  exact pairs_are_distinct _ _ hn (Finset.map_injective f (congrArg Subtype.val eq))

theorem mapped_facet (f : Points ↪ I) (b : Choice) (x : Triple I)
    (h : x∈(CubeCycle.facet 7 b).image (liftTriple f)) :
    ∃ i : Fin 7, x.val=(vertex (i,b i)).map f := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact ⟨i,rfl⟩

theorem compatible (f : Points ↪ I) (s : Finset (CubeCycle.Alphabet 7))
    (h : CubeCycle.family 7 s) :
    pairwiseMeet (s.image (liftTriple f)) := by
  obtain ⟨b,hb⟩ := h
  intro x hx y hy
  have hx' := image_subset_image hb hx
  have hy' := image_subset_image hb hy
  obtain ⟨i,ei⟩ := mapped_facet f b x hx'
  obtain ⟨j,ej⟩ := mapped_facet f b y hy'
  have hix : vertex (i,b i)∈face b := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hiy : vertex (j,b j)∈face b := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  obtain ⟨v,hv⟩ := face_intersect b _ _ hix hiy
  refine ⟨f v,?_⟩
  change f v∈x.val ∩ y.val
  rw [ei,ej]
  exact mem_inter.mpr ⟨mem_map_of_mem _ (mem_inter.mp hv).1,mem_map_of_mem _ (mem_inter.mp hv).2⟩

abbrev Ambient := Face (pairwiseMeet (I:=I))
noncomputable abbrev ambientComplex := complex (pairwiseMeet (I:=I)) KneserColumn.mutual_closed

def marker (f : Points ↪ I) (b : Choice) : Ambient (I:=I) :=
  ⟨(CubeCycle.facet 7 b).image (liftTriple f),compatible f _ (CubeCycle.facetBasis 7 b).property⟩

theorem marker_inj (f : Points ↪ I) : Function.Injective (marker f) := by
  intro b c eq
  apply face_injective
  rw [←geometry_facet b,←geometry_facet c]
  apply congrArg geometry
  apply Finset.image_injective (lift_inj f)
  exact congrArg Subtype.val eq

noncomputable def pairedCycle (f : Points ↪ I) : Ambient (I:=I) → ℤ :=
  Relabel.chain (CubeCycle.family 7) pairwiseMeet (liftTriple f) (CubeCycle.chainVector 7)

theorem pairedCycle_closed (f : Points ↪ I) : (ambientComplex (I:=I)).d (pairedCycle f)=0 := by
  unfold pairedCycle
  rw [Relabel.commutes _ _ _ (CubeCycle.family_del 7) KneserColumn.mutual_closed (compatible f),
    CubeCycle.chainVector_cycle,map_zero]

theorem pairedCycle_formula (f : Points ↪ I) (a : Ambient (I:=I)) :
    pairedCycle f a = ∑ b : Choice,
      if marker f b=a then
        Relabel.orientation (liftTriple f) (CubeCycle.facet 7 b) * CubeCycle.weight 7 b
      else 0 := by
  classical
  change (∑ s : Face (CubeCycle.family 7),
    Relabel.entry (liftTriple f) a.val s.val * CubeCycle.chainVector 7 s) = _
  simp only [CubeCycle.chainVector,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (CubeCycle.facetBasis 7 b)]
  · rw [if_pos rfl,Relabel.entry_eq _ _ _ (lift_inj f).injOn]
    simp only [CubeCycle.facetBasis]
    by_cases h : marker f b=a
    · have he := congrArg Subtype.val h
      change (CubeCycle.facet 7 b).image (liftTriple f)=a.val at he
      rw [if_pos h,if_pos he]
    · have hep : ¬(CubeCycle.facet 7 b).image (liftTriple f)=a.val := fun he => h (Subtype.ext he)
      rw [if_neg h,if_neg hep,zero_mul]
  · intro s _ sn
    rw [if_neg sn,mul_zero]
  · simp

theorem paired_at (f : Points ↪ I) (b : Choice) :
    pairedCycle f (marker f b)=
      Relabel.orientation (liftTriple f) (CubeCycle.facet 7 b) * CubeCycle.weight 7 b := by
  classical
  rw [pairedCycle_formula,sum_eq_single_of_mem b (mem_univ _)]
  · simp
  · intro c _ ne
    exact if_neg (fun h => ne (marker_inj f h))

theorem paired_unit (f : Points ↪ I) (b : Choice) :
    IsUnit (pairedCycle f (marker f b)) := by
  rw [paired_at]
  exact (Relabel.orientation_unit _ _).mul (CubeCycle.weight_unit 7 _)

theorem marker_coeff_zero (f : Points ↪ I) (b : Choice) (mark : b=base ∨ b=exchanged)
    (a : Ambient (I:=I)) : coeff (marker f b).val a.val=0 := by
  classical
  by_contra nn
  obtain ⟨t,ht,erase⟩ := coeff_support nn
  have hits (i : Fin 7) : (t.val ∩ (vertex (i,b i)).map f).Nonempty := by
    let u := liftTriple f (CubeCycle.tag 7 b i)
    have hm : u ∈ (marker f b).val := mem_image_of_mem _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    have ha : u ∈ a.val := mem_of_mem_erase (erase ▸ hm)
    exact a.property _ ht _ ha
  obtain ⟨e,he,eq⟩ := marked_global_maximal f t.val t.property b mark hits
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have hz : t=liftTriple f (CubeCycle.tag 7 b i) := Subtype.ext eq
  have mem : t∈(marker f b).val :=
    hz ▸ mem_image_of_mem _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  exact (not_mem_erase t a.val) (erase ▸ mem)

theorem paired_not_boundary (f : Points ↪ I) :
    ¬ ∃ x : Ambient (I:=I)→ℤ, (ambientComplex (I:=I)).d x=pairedCycle f := by
  rintro ⟨x,h⟩
  have eq := congrFun h (marker f base)
  change (∑ b : Ambient (I:=I), coeff (marker f base).val b.val * x b) =
    pairedCycle f (marker f base) at eq
  simp only [marker_coeff_zero f base (Or.inl rfl),zero_mul,sum_const_zero] at eq
  exact (paired_unit f base).ne_zero eq.symm

#print axioms pairedCycle_closed
#print axioms paired_unit
#print axioms marker_coeff_zero
#print axioms paired_not_boundary
end KneserIntegral.Fano
