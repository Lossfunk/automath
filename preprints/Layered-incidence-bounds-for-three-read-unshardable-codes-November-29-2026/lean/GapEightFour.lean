import GapEightLayout
import FixedGapFrontier
import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Sum

namespace Unshardable.GapEightFour

structure Layout (M V : Type) [Fintype M] [DecidableEq M] [DecidableEq V] where
  support : M → Finset V
  support_size : ∀ i, (support i).card ≤ 3
  pivot : M → V
  pivot_inj : Function.Injective pivot
  pivot_mem : ∀ i, pivot i ∈ support i
  cover : ∀ E : Finset V, E.card ≤ 5 → 3 * E.card ≤ 2 * (affected support E).card

section Sum
variable {M N V W : Type} [Fintype M] [Fintype N] [Fintype V] [Fintype W] [DecidableEq M] [DecidableEq N] [DecidableEq V] [DecidableEq W]

def appendSupport (L : Layout M V) (R : Layout N W) : M ⊕ N → Finset (V ⊕ W)
  | .inl i => (L.support i).disjSum ∅
  | .inr j => (∅ : Finset V).disjSum (R.support j)

theorem sum_affected (L : Layout M V) (R : Layout N W) (E : Finset (V ⊕ W)) :
    affected (appendSupport L R) E =
      (affected L.support E.toLeft).disjSum (affected R.support E.toRight) := by
  apply Finset.ext
  intro i
  cases i with
  | inl i =>
    rw [Finset.inl_mem_disjSum, mem_affected, mem_affected]
    constructor
    · rintro ⟨v, hv, hm⟩
      cases v with
      | inl w => exact ⟨w, by simpa using hv, by simpa [appendSupport] using hm⟩
      | inr w => simp [appendSupport] at hm
    · rintro ⟨w, hw, hm⟩
      exact ⟨.inl w, by simpa using hw, by simpa [appendSupport] using hm⟩
  | inr i =>
    rw [Finset.inr_mem_disjSum, mem_affected, mem_affected]
    constructor
    · rintro ⟨v, hv, hm⟩
      cases v with
      | inl w => simp [appendSupport] at hm
      | inr w => exact ⟨w, by simpa using hv, by simpa [appendSupport] using hm⟩
    · rintro ⟨w, hw, hm⟩
      exact ⟨.inr w, by simpa using hw, by simpa [appendSupport] using hm⟩

def append (L : Layout M V) (R : Layout N W) : Layout (M ⊕ N) (V ⊕ W) where
  support := appendSupport L R
  support_size := by
    rintro (i|i)
    · simpa [appendSupport] using L.support_size i
    · simpa [appendSupport] using R.support_size i
  pivot := Sum.map L.pivot R.pivot
  pivot_inj := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (L.pivot_inj (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (R.pivot_inj (Sum.inr.inj h))
  pivot_mem := by
    rintro (i|i)
    · simpa [appendSupport] using L.pivot_mem i
    · simpa [appendSupport] using R.pivot_mem i
  cover := by
    intro E hE
    have hL := L.cover E.toLeft ((Finset.card_toLeft_le (u := E)).trans hE)
    have hR := R.cover E.toRight ((Finset.card_toRight_le (u := E)).trans hE)
    rw [sum_affected, Finset.card_disjSum]
    have h := Finset.card_toLeft_add_card_toRight (u := E)
    omega
end Sum

#print axioms append

structure SizedLayout (k n : ℕ) where
  M : Type
  V : Type
  finM : Fintype M
  finV : Fintype V
  decM : DecidableEq M
  decV : DecidableEq V
  dim : @Fintype.card M finM = k
  len : @Fintype.card V finV = n
  core : @Layout M V finM decM decV

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem realize_sized {k a : ℕ} (L : SizedLayout k (k+4))
    (ha : 0 < a) (hf : k+4 ≤ 2^a) (hbase : 3 ≤ 2^a) :
    let K := GaloisField 2 (a*3)
    letI : Fintype K := Fintype.ofFinite _
    letI := L.finM
    letI := L.finV
    letI := L.decM
    letI := L.decV
    ∃ C : (L.M→K) →ₗ[K] (L.V→K), Locality C 3 ∧ MDS C ∧ GapAt C 8 := by
  let K := GaloisField 2 (a*3)
  letI : Fintype K := Fintype.ofFinite _
  letI := L.finM
  letI := L.finV
  letI := L.decM
  letI := L.decV
  obtain ⟨C,hl,hm,hs,hb⟩ := prime_layout 2 a 3 ha (by decide)
    (show Fintype.card L.V ≤ 2^a by simpa only [L.len] using hf) hbase
    L.core.support L.core.support_size L.core.pivot L.core.pivot_inj L.core.pivot_mem
  refine ⟨C,hl,hm,gap_from_layout C L.core.support 4 8 (by rw [L.len,L.dim]) hs hb ?_⟩
  intro E hE
  have H := L.core.cover E (by omega)
  omega

theorem lower_below_90 {A M V : Type} [Fintype A] [Fintype M] [Fintype V]
    [DecidableEq M] [DecidableEq V] (C : (M → A) → V → A)
    (hA : 1 < Fintype.card A) (hk : 0 < Fintype.card M)
    (hk90 : Fintype.card M < 90)
    (hLocal : Locality C 3) (hGap : GapAt C 8) :
    Fintype.card M + 4 ≤ Fintype.card V := by
  have H := fixed_gap_eight_redundancy_lower C hA hk hLocal hGap
  by_contra! h
  exact (not_le_of_gt hk90) (H.2 (by omega))

#print axioms realize_sized
#print axioms lower_below_90
end Unshardable.GapEightFour
