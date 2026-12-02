import FanoGeometry
import CubeCycle

namespace KneserIntegral.Fano
open Finset
open scoped BigOperators

def geometry (a : Finset (CubeCycle.Alphabet 7)) : Finset (Finset Points) :=
  a.image (fun z => vertex (ofLex z))

theorem geometry_facet (b : Choice) : geometry (CubeCycle.facet 7 b)=face b := by
  simp only [geometry,CubeCycle.facet,image_image]
  rfl

def coefficient (s : Finset (Finset Points)) : ℤ :=
  ∑ b : Choice, if face b=s then CubeCycle.weight 7 b else 0

theorem at_face (b : Choice) : coefficient (face b)=CubeCycle.weight 7 b := by
  classical
  unfold coefficient
  rw [sum_eq_single_of_mem b (mem_univ _)]
  · simp
  · intro y _ h
    simp [Function.Injective.eq_iff face_injective,h]

theorem marked_units :
    IsUnit (coefficient (face base)) ∧ IsUnit (coefficient (face exchanged)) := by
  rw [at_face,at_face]
  exact ⟨CubeCycle.weight_unit 7 _,CubeCycle.weight_unit 7 _⟩

theorem other_mark_zero (s : Finset (Finset Points))
    (h : ∀ b, face b=s → fanoFacet b)
    (ne0 : s≠face base) (ne1 : s≠face exchanged) : coefficient s=0 := by
  classical
  unfold coefficient
  apply sum_eq_zero
  intro b _
  apply if_neg
  intro he
  rcases (face_fano_iff b).mp (h b he) with rfl|rfl
  · exact ne0 he.symm
  · exact ne1 he.symm

#print axioms geometry_facet
#print axioms marked_units
#print axioms other_mark_zero
end KneserIntegral.Fano
