import QuadraticTypes
import GapEightComplete
import GapEightFourComplete

namespace Unshardable
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem fixed_gap_eight_three_quadratic (k d : ℕ) (hk : 90 ≤ k) (hd : 0 < d)
    (hq : k+3 ≤ 2^d) :
    let K := GaloisField 2 (d*2)
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (Fin k → K) →ₗ[K] (Fin (k+3) → K), Locality C 3 ∧ MDS C ∧ GapAt C 8 := by
  let K := GaloisField 2 (d*2)
  letI : Fintype K := Fintype.ofFinite _
  let P (x y : ℕ) : Prop :=
    ∃ C : (Fin x → K) →ₗ[K] (Fin y → K), Locality C 3 ∧ MDS C ∧ GapAt C 8
  let L := GapEight.optimalLayout k hk
  letI := L.finM
  letI := L.finV
  letI := L.decM
  letI := L.decV
  have h := prime_quadratic_finite_gap 2 d 3 8 hd
    (show 0 < Fintype.card L.M by rw [L.dim]; omega)
    (show Fintype.card L.V ≤ 2^d by rwa [L.len])
    (show Fintype.card L.V = Fintype.card L.M+3 by rw [L.len,L.dim])
    (Or.inl rfl) L.core.support L.core.support_size L.core.pivot L.core.pivot_inj
    L.core.pivot_mem (fun E hE => by have hc := L.core.cover E (by omega); omega)
  change P (@Fintype.card L.M L.finM) (@Fintype.card L.V L.finV) at h
  rw [L.dim,L.len] at h
  exact h

theorem fixed_gap_eight_four_quadratic (k : ℕ) (hk : 44 ≤ k) (h90 : k < 90) :
    let K := GaloisField 2 14
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (Fin k → K) →ₗ[K] (Fin (k+4) → K), Locality C 3 ∧ MDS C ∧ GapAt C 8 := by
  let K := GaloisField 2 (7*2)
  letI : Fintype K := Fintype.ofFinite _
  let P (x y : ℕ) : Prop :=
    ∃ C : (Fin x → K) →ₗ[K] (Fin y → K), Locality C 3 ∧ MDS C ∧ GapAt C 8
  let L := GapEightFour.layouts k hk
  letI := L.finM
  letI := L.finV
  letI := L.decM
  letI := L.decV
  have h := prime_quadratic_finite_gap 2 7 4 8 (by decide)
    (show 0 < Fintype.card L.M by rw [L.dim]; omega)
    (show Fintype.card L.V ≤ 2^7 by rw [L.len]; change k+4 ≤ 128; omega)
    (show Fintype.card L.V = Fintype.card L.M+4 by rw [L.len,L.dim])
    (Or.inr rfl) L.core.support L.core.support_size L.core.pivot L.core.pivot_inj
    L.core.pivot_mem (fun E hE => by have hc := L.core.cover E (by omega); omega)
  change P (@Fintype.card L.M L.finM) (@Fintype.card L.V L.finV) at h
  rw [L.dim,L.len] at h
  exact h

#print axioms fixed_gap_eight_three_quadratic
#print axioms fixed_gap_eight_four_quadratic
end Unshardable
