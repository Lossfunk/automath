import Dominance
import SampleTransfer

open Filter Topology
namespace Coverage
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]

theorem full_plane_from_samples (P : Program k) (f : Form k) (D N : ℕ)
    (hD : D≤N) (hdeg : bound P f≤D) (point : Fin k → ℤ)
    (select : Fin (D+1) → Fin k) (h : (sampleMinor P f D point select).det ≠ 0) :
    (degreePlane D N : Set (Fin (N+1) → K)) ⊆ vanishingHull (circuits P.length N) := by
  have hn := det_from_samples P f D point select hdeg h
  have hm : IsUnit (minor P f D (fun i => (point i : K)) select).det :=
    det_cast_nonzero P f D point select hn
  exact degree_in_hull_of_nhds P f D N hD hdeg _
    (neighbourhood_out P f D (fun i => (point i : K)) select hm)

theorem exact_open_from_samples (P : Program k) (f : Form k) (D : ℕ)
    (hdeg : bound P f≤D) (point : Fin k → ℤ)
    (select : Fin (D+1) → Fin k) (h : (sampleMinor P f D point select).det ≠ 0) :
    ∃ U : Set (Fin (D+1) → K), IsOpen U ∧ U.Nonempty ∧ U ⊆ circuits P.length D := by
  have hn := det_from_samples P f D point select hdeg h
  have hm : IsUnit (minor P f D (fun i => (point i : K)) select).det :=
    det_cast_nonzero P f D point select hn
  obtain ⟨s,hs,ho,hme⟩ := mem_nhds_iff.mp
    (neighbourhood_out P f D (fun i => (point i : K)) select hm)
  refine ⟨s,ho,⟨_,hme⟩,?_⟩
  intro v hv
  obtain ⟨θ,rfl⟩ := hs hv
  exact ⟨polynomial θ P f,pol_output θ P f,vector_coeff P f D θ⟩

end Coverage
#print axioms Coverage.full_plane_from_samples
#print axioms Coverage.exact_open_from_samples
