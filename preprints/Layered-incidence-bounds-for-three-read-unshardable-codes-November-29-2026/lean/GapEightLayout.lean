import GapEightBlock13
import Mathlib.Data.Finset.Sum

namespace Unshardable.GapEight

structure Layout (M V : Type) [Fintype M] [DecidableEq M] [DecidableEq V] where
  support : M → Finset V
  support_size : ∀ i, (support i).card ≤ 3
  pivot : M → V
  pivot_inj : Function.Injective pivot
  pivot_mem : ∀ i, pivot i ∈ support i
  cover : ∀ E : Finset V, E.card ≤ 4 → 2 * E.card ≤ (affected support E).card

def balanced : Layout (Fin 13) (Fin 13) :=
  ⟨balanced_support,balanced_support_size,id,fun _ _ h => h,balanced_pivot_mem,balanced_cover⟩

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

def extend13 {k n : ℕ} (L : SizedLayout k n) : SizedLayout (k+13) (n+13) := by
  letI := L.finM
  letI := L.finV
  letI := L.decM
  letI := L.decV
  exact ⟨L.M ⊕ Fin 13,L.V ⊕ Fin 13,inferInstance,inferInstance,inferInstance,
    inferInstance,by simp [L.dim],by simp [L.len],append L.core balanced⟩

def layouts_from_seeds
    (seed : ∀ (j : ℕ), 90 ≤ j → j < 103 → SizedLayout j (j+3))
    (k : ℕ) (hk : 90 ≤ k) : SizedLayout k (k+3) := by
  by_cases hsmall : k < 103
  · exact seed k hk hsmall
  · have hi : 90 ≤ k-13 := by omega
    have h₁ : k-13+13=k := by omega
    have h₂ : k-13+3+13=k+3 := by omega
    exact h₁ ▸ h₂ ▸ extend13 (layouts_from_seeds seed (k-13) hi)
termination_by k
decreasing_by omega

#print axioms layouts_from_seeds

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem realize_sized {k a : ℕ} (L : SizedLayout k (k+3))
    (ha : 0 < a) (hf : k+3 ≤ 2^a) (hbase : 3 ≤ 2^a) :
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
  refine ⟨C,hl,hm,gap_from_layout C L.core.support 3 8 (by rw [L.len,L.dim]) hs hb ?_⟩
  intro E hE
  simpa only [hE] using L.core.cover E (by omega)

#print axioms realize_sized
end Unshardable.GapEight
