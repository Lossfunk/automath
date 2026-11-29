import QuadraticField
import GapEightSeed0
import GapEightSmall12

open Finset
namespace Unshardable

theorem prime_quadratic_finite_gap {M V : Type*} [Fintype M] [Fintype V]
    [DecidableEq M] [DecidableEq V] (p d r s : ℕ) [Fact p.Prime]
    (hd : 0 < d) (hk : 0 < Fintype.card M) (hq : Fintype.card V ≤ p^d)
    (hn : Fintype.card V = Fintype.card M+r) (hr : r=3 ∨ r=4)
    (S : M → Finset V) (hS : ∀ i, (S i).card ≤ 3)
    (a : M → V) (ha : Function.Injective a) (haS : ∀ i, a i ∈ S i)
    (hcov : ∀ E : Finset V, E.card = r+1 → s ≤ (affected S E).card) :
    let K := GaloisField p (d*2)
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (Fin (Fintype.card M) → K) →ₗ[K] (Fin (Fintype.card V) → K),
      Locality C 3 ∧ MDS C ∧ GapAt C s := by
  classical
  let em := Fintype.equivFin M
  let ev := Fintype.equivFin V
  let SS (i : Fin (Fintype.card M)) := (S (em.symm i)).map ev.toEmbedding
  let aa := ev ∘ a ∘ em.symm
  have hSS : ∀ i, (SS i).card ≤ 3 := by intro i; simpa [SS] using hS (em.symm i)
  have haa : Function.Injective aa := ev.injective.comp (ha.comp em.symm.injective)
  have haaS : ∀ i, aa i ∈ SS i := by
    intro i
    exact Finset.mem_map.mpr ⟨_,haS (em.symm i),rfl⟩
  apply prime_quadratic_gap p d r s hd hk hq hn hr SS hSS aa haa haaS
  intro E hE
  let E' := E.map ev.symm.toEmbedding
  have hE' : E'.card = r+1 := by simpa [E'] using hE
  have h := hcov E' hE'
  rw [← Finset.card_map (f:= em.toEmbedding)] at h
  apply h.trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨v,hv,hjv⟩ := (mem_affected S E' j).mp hj
  obtain ⟨k,hk',rfl⟩ := Finset.mem_map.mp hv
  refine (mem_affected SS E _).mpr ⟨k,hk',?_⟩
  exact Finset.mem_map.mpr ⟨ev.symm k,by simpa using hjv,by simp⟩

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem quadratic_ninety_at_ninety_three :
    let K := GaloisField 2 14
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (Fin 90 → K) →ₗ[K] (Fin 93 → K), Locality C 3 ∧ MDS C ∧ GapAt C 8 := by
  exact prime_quadratic_gap 2 7 3 8 (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) GapEight.Seed0.support GapEight.Seed0.hSize GapEight.Seed0.pivot
    GapEight.Seed0.hInj GapEight.Seed0.hPivot
    (fun E hE => by have h := GapEight.Seed0.hCover E (by omega); omega)

theorem quadratic_forty_four_at_forty_eight :
    let K := GaloisField 2 14
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (Fin 44 → K) →ₗ[K] (Fin 48 → K), Locality C 3 ∧ MDS C ∧ GapAt C 8 := by
  let L := GapEightFour.Small12.four
  letI := L.finM
  letI := L.finV
  letI := L.decM
  letI := L.decV
  have h := prime_quadratic_finite_gap 2 7 4 8 (by decide)
    (show 0 < Fintype.card L.M by rw [L.dim]; decide)
    (show Fintype.card L.V ≤ 2^7 by rw [L.len]; decide)
    (show Fintype.card L.V = Fintype.card L.M+4 by rw [L.len,L.dim])
    (Or.inr rfl) L.core.support L.core.support_size L.core.pivot L.core.pivot_inj
    L.core.pivot_mem (fun E hE => by have hc := L.core.cover E (by omega); omega)
  simpa only [L.dim,L.len] using h

#print axioms prime_quadratic_finite_gap
#print axioms quadratic_ninety_at_ninety_three
#print axioms quadratic_forty_four_at_forty_eight
end Unshardable
