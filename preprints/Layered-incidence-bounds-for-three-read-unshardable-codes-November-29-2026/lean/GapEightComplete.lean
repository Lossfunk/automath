import GapEightSeed0
import GapEightSeed1
import GapEightSeed2
import GapEightSeed3
import GapEightSeed4
import GapEightSeed5
import GapEightSeed6
import GapEightSeed7
import GapEightSeed8
import GapEightSeed9
import GapEightSeed10
import GapEightSeed11
import GapEightSeed12
import FixedGapFrontier

namespace Unshardable.GapEight

def allSeeds (j : ℕ) (hle : 90 ≤ j) (hlt : j < 103) : SizedLayout j (j+3) := by
  by_cases h0 : j = 90
  · subst j
    exact Seed0.layout
  by_cases h1 : j = 91
  · subst j
    exact Seed1.layout
  by_cases h2 : j = 92
  · subst j
    exact Seed2.layout
  by_cases h3 : j = 93
  · subst j
    exact Seed3.layout
  by_cases h4 : j = 94
  · subst j
    exact Seed4.layout
  by_cases h5 : j = 95
  · subst j
    exact Seed5.layout
  by_cases h6 : j = 96
  · subst j
    exact Seed6.layout
  by_cases h7 : j = 97
  · subst j
    exact Seed7.layout
  by_cases h8 : j = 98
  · subst j
    exact Seed8.layout
  by_cases h9 : j = 99
  · subst j
    exact Seed9.layout
  by_cases h10 : j = 100
  · subst j
    exact Seed10.layout
  by_cases h11 : j = 101
  · subst j
    exact Seed11.layout
  by_cases h12 : j = 102
  · subst j
    exact Seed12.layout
  omega

def optimalLayout (k : ℕ) (hk : 90 ≤ k) : SizedLayout k (k+3) :=
  layouts_from_seeds allSeeds k hk

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Exact redundancy-three upper bound at a fixed gap of eight,
valid at every dimension at or above ninety. -/
theorem fixed_gap_eight_upper (k a : ℕ) (hk : 90 ≤ k) (ha : 0 < a)
    (hf : k+3 ≤ 2^a) :
    let L := optimalLayout k hk
    let K := GaloisField 2 (a*3)
    letI : Fintype K := Fintype.ofFinite _
    letI := L.finM
    letI := L.finV
    letI := L.decM
    letI := L.decV
    ∃ C : (L.M→K) →ₗ[K] (L.V→K), Locality C 3 ∧ MDS C ∧ GapAt C 8 := by
  exact realize_sized (optimalLayout k hk) ha hf (by omega)

#print axioms fixed_gap_eight_upper
#print axioms fixed_gap_eight_redundancy_lower
end Unshardable.GapEight
