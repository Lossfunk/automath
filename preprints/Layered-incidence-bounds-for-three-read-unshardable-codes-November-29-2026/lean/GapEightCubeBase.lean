import GapEightPatch

open Finset BigOperators
namespace Unshardable.GapEight

def cubeInc (v : Fin 3 × Fin 31) : Finset (Fin 3 × Fin 30) :=
  (Cube31.inc v.2).map (Cube31.emb v.1)

theorem cubeInc_eq (v : Fin 3 × Fin 31) : cubeInc v = incidence Cube31.productSupport v := by
  apply Finset.ext
  rintro ⟨g,i⟩
  rcases v with ⟨h,v⟩
  simp [cubeInc,Cube31.productSupport,Cube31.emb,incidence,← Cube31.inc_eq,and_comm,eq_comm]

theorem cube_cover (E : Finset (Fin 3 × Fin 31)) (hE : E.card ≤ 4) :
    2 * E.card ≤ (E.biUnion cubeInc).card := by
  have hs := Cube31.card_slices E
  have ho := Cube31.card_slices (affected Cube31.productSupport E)
  simp only [Cube31.affected_slice] at ho
  have heach (g : Fin 3) : (Cube31.slice E g).card ≤ 4 := by
    have HH := Finset.single_le_sum (f := fun g => (Cube31.slice E g).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
    exact (HH.trans_eq hs.symm).trans hE
  have H := Finset.sum_le_sum (s := Finset.univ)
    (fun g _ => Cube31.local_cover (Cube31.slice E g) (heach g))
  rw [← Finset.mul_sum,← hs,← ho] at H
  rw [show cubeInc = incidence Cube31.productSupport from funext cubeInc_eq]
  exact H

#print axioms cube_cover
end Unshardable.GapEight
