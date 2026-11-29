import NearFull
import NearFullField
import Mathlib.Tactic.FinCases

namespace Unshardable
open PrescribedRS
open scoped BigOperators

def support30 : Fin 28 → Finset (Fin 30) := fun i =>
  ![{0,10,13},{0,11,12},{1,6,14},{1,7,13},{1,8,12},{2,5,14},{2,7,11},{2,8,10},{3,5,13},{3,6,11},{3,8,9},{4,5,12},{4,6,10},{4,7,9},{15,25,28},{15,26,27},{16,21,29},{16,22,28},{16,23,27},{17,20,29},{17,22,26},{17,23,25},{18,20,28},{18,21,26},{18,23,24},{19,20,27},{19,21,25},{19,22,24}] i
def pivot30 : Fin 28 → Fin 30 := fun i =>
  ![10,0,1,7,8,5,11,2,13,3,9,12,6,4,25,15,16,22,23,20,26,17,28,18,24,27,21,19] i
def incidence30 : Fin 30 → Finset (Fin 28) := fun i =>
  ![{0,1},{2,3,4},{5,6,7},{8,9,10},{11,12,13},{5,8,11},{2,9,12},{3,6,13},{4,7,10},{10,13},{0,7,12},{1,6,9},{1,4,11},{0,3,8},{2,5},{14,15},{16,17,18},{19,20,21},{22,23,24},{25,26,27},{19,22,25},{16,23,26},{17,20,27},{18,21,24},{24,27},{14,21,26},{15,20,23},{15,18,25},{14,17,22},{16,19}] i
def support7 : Fin 6 → Finset (Fin 7) := fun i =>
  ![{1,2,4},{2,3,5},{3,4,6},{0,4,5},{1,5,6},{0,2,6}] i
def pivot7 : Fin 6 → Fin 7 := fun i =>
  ![1,2,3,4,5,0] i
def incidence7 : Fin 7 → Finset (Fin 6) := fun i =>
  ![{3,5},{0,4},{0,1,5},{1,2},{0,2,3},{1,3,4},{2,4,5}] i
-- Equality witness (23, 24, 29)

theorem check30_incidence (v : Fin 30) : incidence support30 v = incidence30 v := by
  fin_cases v <;> decide

theorem check30_size : ∀ i, (support30 i).card ≤ 3 := by decide

theorem check30_pivot_mem : ∀ i, pivot30 i ∈ support30 i := by decide

theorem check30_pivot_inj : Function.Injective pivot30 := by
  let P := ∀ i j : Fin 28, pivot30 i = pivot30 j → i = j
  change P
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem triples_covered30 (a : Fin 30) :
    ∀ b c : Fin 30, a < b → b < c →
      6 ≤ (incidence30 a ∪ incidence30 b ∪ incidence30 c).card := by
  fin_cases a <;> decide

theorem all_triples30 (E : Finset (Fin 30)) (hE : E.card = 3) :
    6 ≤ (affected support30 E).card := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hE
  have he : ∃ x y z : Fin 30, x < y ∧ y < z ∧
      ({a,b,c} : Finset (Fin 30)) = {x,y,z} := by
    rcases lt_or_gt_of_ne hab with h₁|h₁
    · rcases lt_or_gt_of_ne hbc with h₂|h₂
      · exact ⟨a,b,c,h₁,h₂,rfl⟩
      · rcases lt_or_gt_of_ne hac with h₃|h₃
        · exact ⟨a,c,b,h₃,h₂,by ext i; simp [or_comm,or_left_comm,or_assoc]⟩
        · exact ⟨c,a,b,h₃,h₁,by ext i; simp [or_comm,or_left_comm,or_assoc]⟩
    · rcases lt_or_gt_of_ne hac with h₂|h₂
      · exact ⟨b,a,c,h₁,h₂,by ext i; simp [or_comm,or_left_comm,or_assoc]⟩
      · rcases lt_or_gt_of_ne hbc with h₃|h₃
        · exact ⟨b,c,a,h₃,h₂,by ext i; simp [or_comm,or_left_comm,or_assoc]⟩
        · exact ⟨c,b,a,h₃,h₁,by ext i; simp [or_comm,or_left_comm,or_assoc]⟩
  obtain ⟨x,y,z,hxy,hyz,he⟩ := he
  simpa [he,affected,Finset.biUnion_insert,check30_incidence,Finset.union_assoc] using triples_covered30 x y z hxy hyz

#print axioms triples_covered30
#print axioms all_triples30
end Unshardable

namespace Unshardable
open PrescribedRS
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem fifteen_bit_alphabet : Nat.card (GaloisField 2 15) = 32768 := by
  rw [GaloisField.card 2 15 (by decide)]
  decide

theorem exact_six_at_thirty :
    let K := GaloisField 2 15
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (Fin 28→K) →ₗ[K] (Fin 30→K), Locality C 3 ∧ MDS C ∧ GapAt C 6 := by
  let K := GaloisField 2 15
  letI : Fintype K := Fintype.ofFinite _
  obtain ⟨C,hl,hm,hS,hM⟩ := prime_layout 2 5 3 (by decide) (by decide)
    (M := Fin 28) (V := Fin 30) (by simp) (by decide) support30 check30_size
    pivot30 check30_pivot_inj check30_pivot_mem
  refine ⟨C,hl,hm,gap_from_layout C support30 2 6 (by simp) hS hM ?_⟩
  exact all_triples30

theorem two_reads_at_thirty {A : Type*} [Fintype A] (C : (Fin 28→A)→Fin 30→A)
    (hA : 1<Fintype.card A) (s : ℕ) (hL : Locality C 2) (hG : GapAt C s) : s≤3 := by
  have H := near_full_gap C 2 2 s (by simp) hL (by simp) (by decide) (by decide) hA hG
  simpa using H

theorem three_reads_ceiling_at_two_redundant {A : Type*} [Fintype A]
    {k n : ℕ} (hk : 0<k) (hn : n=k+2)
    (C : (Fin k→A)→Fin n→A) (hA : 1<Fintype.card A) (s : ℕ)
    (hL : Locality C 3) (hG : GapAt C s) : s≤6 := by
  have H := near_full_gap C 3 2 s (by simpa using hk) hL (by simpa using hn)
    (by decide) (by decide) hA hG
  exact H.trans (min_le_right _ _)

#print axioms exact_six_at_thirty
#print axioms two_reads_at_thirty
#print axioms three_reads_ceiling_at_two_redundant
end Unshardable
