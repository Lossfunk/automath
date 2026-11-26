import CyclicThree
import Mathlib.Tactic.IntervalCases

open Finset
namespace Unshardable

def smallSupp (n : ℕ) (i : Fin (n-1)) : Finset (Fin n) :=
  (Finset.range (min 3 (n-1))).image (fun j =>
    (⟨(i.val+j)%n,Nat.mod_lt _ (by have := i.isLt; omega)⟩ : Fin n))

def smallPivot (n : ℕ) (i : Fin (n-1)) : Fin n :=
  ⟨i.val, by have := i.isLt; omega⟩

theorem small_cert (n : ℕ) (hn : 2≤n) (hN : n≤6) :
    (∀ i, (smallSupp n i).card≤3) ∧ (∀ i, smallPivot n i ∈ smallSupp n i) ∧
    (∀ u v : Fin n, u≠v → min 3 (n-1)≤(affected (smallSupp n) {u,v}).card) := by
  interval_cases n <;> decide

theorem one_redundant_limit {A : Type*} [Fintype A] {k n : ℕ} (hk : 0<k) (hn : n=k+1)
    (C : (Fin k→A)→Fin n→A) (hA : 1<Fintype.card A) (s : ℕ)
    (hL : Locality C 3) (hG : GapAt C s) :
    s≤(if 7≤n then 4 else min 3 k) := by
  have H := near_full_gap C 3 1 s (by simpa using hk) hL (by simpa using hn)
    (by decide) (by decide) hA hG
  have hsk : s≤k := H.trans (by simp)
  have h4 : s≤4 := H.trans (by simp)
  by_cases h : 7≤n
  · simpa [h] using h4
  · have h3 : s≤3 := by
      by_contra! he
      have hG4 : GapAt C 4 := fun T hr => (show 4≤s by omega).trans (hG T hr)
      have hlen := optimum_requires_length C 3 1 hA hL (by simpa using hn) (by decide)
        (by decide) (by simpa using hk) hG4
      simp at hlen
      exact h hlen
    simpa [h] using (le_min h3 hsk)

theorem small_one_redundant_attains (p a n : ℕ) [Fact p.Prime]
    (ha : 0<a) (hn : 2≤n) (hN : n≤6) (hF : n≤p^a) (hQ : 3≤p^a) :
    let K := GaloisField p (a*3)
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (Fin (n-1)→K) →ₗ[K] (Fin n→K),
      Locality C 3 ∧ MDS C ∧ GapAt C (min 3 (n-1)) := by
  let K := GaloisField p (a*3)
  letI : Fintype K := Fintype.ofFinite _
  obtain ⟨hS,hmem,hcov⟩ := small_cert n hn hN
  have hi : Function.Injective (smallPivot n) := by
    intro i j hh
    exact Fin.ext (congrArg (fun x : Fin n => x.val) hh)
  obtain ⟨C,hl,hm,hSmall,hM⟩ := prime_layout p a 3 ha (by decide)
    (M := Fin (n-1)) (V := Fin n) (by simpa using hF) hQ (smallSupp n) hS
    (smallPivot n) hi hmem
  have hh : Fintype.card (Fin n) = Fintype.card (Fin (n-1))+1 := by
    simp
    omega
  refine ⟨C,hl,hm,gap_from_layout C (smallSupp n) 1 (min 3 (n-1)) hh hSmall hM ?_⟩
  intro E hE
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hE
  exact hcov u v huv

#print axioms small_one_redundant_attains
#print axioms one_redundant_limit
end Unshardable
