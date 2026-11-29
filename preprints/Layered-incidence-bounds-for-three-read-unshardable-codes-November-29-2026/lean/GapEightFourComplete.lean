import GapEightArc13
import GapEightArc14
import GapEightArc15
import GapEightArc16
import GapEightArc17
import GapEightArc18
import GapEightArc19
import GapEightArc20
import GapEightArc21
import GapEightArc22
import GapEightArc23
import GapEightArc24

namespace Unshardable.GapEightFour

def smallSized : SizedLayout 11 12 :=
  ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,by simp,by simp,Small12.layout⟩

def base (k : ℕ) (h₁ : 44 ≤ k) (h₂ : k < 57) : SizedLayout k (k+4) := by
  by_cases h44 : k = 44
  · subst k
    exact Small12.four
  by_cases h45 : k = 45
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc13)
  by_cases h46 : k = 46
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc14)
  by_cases h47 : k = 47
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc15)
  by_cases h48 : k = 48
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc16)
  by_cases h49 : k = 49
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc17)
  by_cases h50 : k = 50
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc18)
  by_cases h51 : k = 51
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc19)
  by_cases h52 : k = 52
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc20)
  by_cases h53 : k = 53
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc21)
  by_cases h54 : k = 54
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc22)
  by_cases h55 : k = 55
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc23)
  by_cases h56 : k = 56
  · subst k
    exact sumSized (sumSized (sumSized smallSized smallSized) smallSized) (cyDropSized arc24)
  omega

def layouts (k : ℕ) (hk : 44 ≤ k) : SizedLayout k (k+4) := by
  by_cases h : k < 57
  · exact base k hk h
  · have hi : 44 ≤ k-13 := by omega
    have h₁ : k-13+13=k := by omega
    have h₂ : k-13+4+13=k+4 := by omega
    have next : SizedLayout ((k-13)+13) ((k-13+4)+13) :=
      sumSized (layouts (k-13) hi) (cyFullSized arc13)
    rw [h₁,h₂] at next
    exact next
termination_by k
decreasing_by omega

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- For data dimensions from 44 through 89, four redundant symbols suffice;
lower_below_90 shows they are also necessary. -/
theorem interval_upper (k : ℕ) (hk : 44 ≤ k) (h90 : k < 90) :
    let L := layouts k hk
    let K := GaloisField 2 21
    letI : Fintype K := Fintype.ofFinite _
    letI := L.finM
    letI := L.finV
    letI := L.decM
    letI := L.decV
    ∃ C : (L.M→K) →ₗ[K] (L.V→K), Locality C 3 ∧ MDS C ∧ GapAt C 8 := by
  exact realize_sized (layouts k hk) (a := 7) (by decide) (by change k+4 ≤ 128; omega)
    (by decide)

#print axioms interval_upper
#print axioms lower_below_90
end Unshardable.GapEightFour
