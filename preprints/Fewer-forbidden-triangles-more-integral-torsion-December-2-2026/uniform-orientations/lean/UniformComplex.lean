import UniformChains
import CertifiedCompression

noncomputable section
namespace UniformRestriction
open TriangleLocal TriangleCertified

variable (a : ComplexData) (v : a.Valid) (keep : ℕ → Bool)

def selectedCycle : AddSubgroup Vec :=
  chains (selected keep a.degree5) ⊓ (linMap a.d).ker

abbrev stable := ∀ s ∈ a.degree5, ∀ x ∈ a.d s, keep s = keep x.1

def restrictCycle (h : stable a keep) : a.cycle →+ selectedCycle a keep where
  toFun x := ⟨linMap (maskedCol keep) x,
    ⟨(forget keep a.degree5 ⟨x,x.2.1⟩).2,by
      change linMap a.d (linMap (maskedCol keep) x) = 0
      rw [← mask_commutes keep a.d a.degree5 h x.2.1, (show linMap a.d x = 0 from x.2.2),map_zero]⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def includeCycle : selectedCycle a keep →+ a.cycle where
  toFun x := ⟨x,⟨selected_subset keep a.degree5 x.2.1,x.2.2⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrictCycle_surj (h : stable a keep) :
    Function.Surjective (restrictCycle a keep h) :=
  fun x => ⟨includeCycle a keep x,Subtype.ext (filter_eq_self keep a.degree5 x.2.1)⟩

def selectedBd (h : stable a keep) : chains (selected keep a.degree6) →+ selectedCycle a keep :=
  (restrictCycle a keep h).comp ((a.bd v).comp (includeSelected keep a.degree6))

theorem selectedBd_formula (h : stable a keep) (x : chains (selected keep a.degree6)) :
    ((selectedBd a v keep h x : selectedCycle a keep) : Vec) =
      linMap (fun s => (a.d s).filter (fun w => keep w.1)) x := by
  change linMap (maskedCol keep) (linMap a.d x) = _
  apply column_ext ((linMap (maskedCol keep)).comp (linMap a.d))
    (linMap (fun s => (a.d s).filter (fun w => keep w.1))) ?_ x.2
  intro s hs
  simp only [AddMonoidHom.comp_apply,lmap_single,one_zsmul,raw_mask]

theorem boundary_commutes (h : stable a keep)
    (hm : ∀ s ∈ a.degree6, ∀ x ∈ a.d s, keep x.1=true → keep s=true)
    (x : chains a.degree6) :
    restrictCycle a keep h (a.bd v x) = selectedBd a v keep h (forget keep a.degree6 x) := by
  apply Subtype.ext
  rw [selectedBd_formula]
  exact mask_boundary keep a.d a.degree6 hm x.2

variable (coord : ℕ → Bool)
  (hp : ∀ s ∈ a.degree5, ∀ x ∈ a.project s, keep s = coord x.1)
  (hi : ∀ s ∈ a.compressed, ∀ x ∈ a.basisLift s, coord s = keep x.1)
include hp hi

theorem discarded_lifts (h : stable a keep) :
    (restrictCycle a keep h).ker.map (QuotientAddGroup.mk' (a.bd v).range) =
      (forget coord a.compressed).ker.map
        ((QuotientAddGroup.mk' (a.bd v).range).comp (a.incl v)) := by
  let g : selectedCycle a keep →+ chains (selected coord a.compressed) :=
    (forget coord a.compressed).comp ((a.p v).comp (includeCycle a keep))
  let l : chains (selected coord a.compressed) →+ selectedCycle a keep :=
    (restrictCycle a keep h).comp ((a.incl v).comp (includeSelected coord a.compressed))
  apply image_discarded_coordinates (restrictCycle a keep h) (forget coord a.compressed)
    (a.p v) (a.incl v) g l
  · intro x
    apply Subtype.ext
    change linMap (maskedCol coord) (linMap a.project x) =
      linMap (maskedCol coord) (linMap a.project (linMap (maskedCol keep) x))
    have he := mask_commutes_two keep a.project a.degree5 coord hp x.2.1
    rw [← he]
    exact (filter_eq_self coord a.compressed (forget coord a.compressed (a.p v x)).property).symm
  · intro x
    apply Subtype.ext
    change linMap (maskedCol keep) (linMap a.basisLift x) =
      linMap (maskedCol keep) (linMap a.basisLift (linMap (maskedCol coord) x))
    have he := mask_commutes_two coord a.basisLift a.compressed keep hi x.2
    rw [← he]
    exact (filter_eq_self keep a.degree5 ((restrictCycle a keep h (a.incl v x)).property.1)).symm
  · intro x
    have hx := a.reassemble v x
    have hk := (QuotientAddGroup.eq_zero_iff _).mpr hx
    change (QuotientAddGroup.mk' (a.bd v).range) (x-a.incl v (a.p v x)) = 0 at hk
    rw [map_sub,sub_eq_zero] at hk
    exact hk.symm

/-- The same presentation computes homology for all blockwise selections.
The additional relations are the discarded compressed coordinates after they
are read in the single full normal form. -/
def selectedNormal {Z : Type*} [AddCommGroup Z]
    (n : a.homology v ≃+ Z) (h : stable a keep)
    (hm : ∀ s ∈ a.degree6, ∀ x ∈ a.d s, keep x.1=true → keep s=true) :
    (Z ⧸ ((forget coord a.compressed).ker.map
        ((QuotientAddGroup.mk' (a.bd v).range).comp (a.incl v))).map n.toAddMonoidHom) ≃+
      (selectedCycle a keep ⧸ (selectedBd a v keep h).range) := by
  rw [← discarded_lifts a v keep coord hp hi h]
  exact quotientOfNormalForm (a.bd v) (selectedBd a v keep h) (restrictCycle a keep h)
    (forget keep a.degree6) (boundary_commutes a v keep h hm)
    (forget_surj keep a.degree6) (restrictCycle_surj a keep h) n

end UniformRestriction
#print axioms UniformRestriction.selectedNormal
