import FiveVerify
import SixVerify
import ResultSchema
import Mathlib.Analysis.Complex.Basic

open Filter Topology
namespace Coverage

theorem five_degree20_complex :
    (degreePlane 20 32 : Set (Fin 33 → ℂ)) ⊆ vanishingHull (circuits 5 32) := by
  simpa only [Five.size_prog] using
    (full_plane_from_samples (K:=ℂ) Five.prog Five.out 20 32 (by decide)
      (le_of_eq Five.degree_prog) Five.point Five.select Five.sample_int_det)

theorem six_degree32_complex :
    (degreePlane 32 64 : Set (Fin 65 → ℂ)) ⊆ vanishingHull (circuits 6 64) := by
  simpa only [Six.size_prog] using
    (full_plane_from_samples (K:=ℂ) Six.prog Six.out 32 64 (by decide)
      (le_of_eq Six.degree_prog) Six.point Six.select Six.sample_int_det)

theorem five_degree20_real_open :
    ∃ U : Set (Fin 21 → ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ circuits 5 20 := by
  simpa only [Five.size_prog] using
    (exact_open_from_samples (K:=ℝ) Five.prog Five.out 20
      (le_of_eq Five.degree_prog) Five.point Five.select Five.sample_int_det)

theorem six_degree32_real_open :
    ∃ U : Set (Fin 33 → ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ circuits 6 32 := by
  simpa only [Six.size_prog] using
    (exact_open_from_samples (K:=ℝ) Six.prog Six.out 32
      (le_of_eq Six.degree_prog) Six.point Six.select Six.sample_int_det)
theorem six_degree32_real_zariski :
    (degreePlane 32 64 : Set (Fin 65 → ℝ)) ⊆ vanishingHull (circuits 6 64) := by
  simpa only [Six.size_prog] using
    (full_plane_from_samples (K:=ℝ) Six.prog Six.out 32 64 (by decide)
      (le_of_eq Six.degree_prog) Six.point Six.select Six.sample_int_det)

def coveredRealSix : Set ℕ :=
  {d | d≤64 ∧ (degreePlane d 64 : Set (Fin 65 → ℝ)) ⊆ vanishingHull (circuits 6 64)}

/-- With Zariski closure over the reals, the proposed greatest degree 30
for six products is impossible. This does not assert real Euclidean coverage. -/
theorem not_real_six_degree30 : ¬ IsGreatest coveredRealSix 30 := by
  intro h
  have ha : 32 ∈ coveredRealSix := ⟨by decide,six_degree32_real_zariski⟩
  have hb : (32:ℕ)≤30 := h.2 ha
  omega


end Coverage
#print axioms Coverage.five_degree20_complex
#print axioms Coverage.five_degree20_real_open
#print axioms Coverage.six_degree32_complex
#print axioms Coverage.six_degree32_real_open

#print axioms Coverage.six_degree32_real_zariski
#print axioms Coverage.not_real_six_degree30
