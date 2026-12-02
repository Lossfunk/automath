import EightVerify
import ResultSchema
import FullAmbient
import OperatorTransport
import Mathlib.Analysis.Complex.Basic

open Filter Topology
namespace Coverage

/-- In the full 257-dimensional ambient coefficient space, the entire
degree-at-most-55 plane lies in the Zariski closure of eight-product outputs. -/
theorem eight_degree55_complex :
    (degreePlane 55 256 : Set (Fin 257 → ℂ)) ⊆ vanishingHull (circuits 8 256) := by
  simpa only [Eight.size_prog] using
    (full_plane_from_samples (K:=ℂ) Eight.prog Eight.out 55 256 (by decide)
      (le_of_eq Eight.degree_prog) Eight.point Eight.select Eight.sample_int_det)

/-- There is a nonempty open set of degree-at-most-55 real coefficient vectors
with exact eight-product realizations; this is not whole real Euclidean coverage. -/
theorem eight_degree55_real_open :
    ∃ U : Set (Fin 56 → ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ circuits 8 55 := by
  simpa only [Eight.size_prog] using
    (exact_open_from_samples (K:=ℝ) Eight.prog Eight.out 55
      (le_of_eq Eight.degree_prog) Eight.point Eight.select Eight.sample_int_det)

end Coverage
#print axioms Coverage.eight_degree55_complex
#print axioms Coverage.eight_degree55_real_open
