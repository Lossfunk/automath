import CubeCycle

namespace KneserIntegral.CubeCycle
open Finset SignedFaces SquareZero
open scoped BigOperators
variable (n : ℕ)
local instance (priority := 2000) (n : ℕ) : DecidableEq (Alphabet n) := LinearOrder.toDecidableEq

def family (s : Finset (Alphabet n)) : Prop := ∃ b, s⊆facet n b

theorem family_del (s : Finset (Alphabet n)) (hs : family n s) (i : Alphabet n) :
    family n (s.erase i) := by
  obtain ⟨b,hb⟩ := hs
  exact ⟨b,(erase_subset _ _).trans hb⟩

def facetBasis (b : Choice n) : Face (family n) := ⟨facet n b,⟨b,Subset.rfl⟩⟩

noncomputable def chainVector (a : Face (family n)) : ℤ := by
  classical
  exact ∑ b : Choice n, if a=facetBasis n b then weight n b else 0

theorem chainVector_cycle :
    (complex (family n) (family_del n)).d (chainVector n)=0 := by
  classical
  funext a
  change (∑ t : Face (family n), coeff a.val t.val * chainVector n t)=0
  simp only [chainVector,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ b : Choice n, weight n b * coeff a.val (facet n b) := by
      apply sum_congr rfl
      intro b _
      rw [sum_eq_single (facetBasis n b)]
      · simp [facetBasis,mul_comm]
      · intro t _ h
        simp [h]
      · simp
    _ = 0 := integral_cycle n _

#print axioms chainVector_cycle
end KneserIntegral.CubeCycle
