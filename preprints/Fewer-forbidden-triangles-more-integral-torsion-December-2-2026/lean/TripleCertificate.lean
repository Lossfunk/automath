import TripleParity
import LocalHomology
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open scoped BigOperators
namespace TripleCycle
open TriangleLocal (Vec lin linMap lmap_single lin_raw lin_scale agrees_vec supported)

def pairing (i : Fin 3) : Vec →+ ℤ :=
  Finsupp.liftAddHom fun a => AddMonoidHom.mulLeft (if quick i.val a then 1 else 0)

theorem pairing_raw (i : Fin 3) (s : Chain) : pairing i (lin s) = parityEvalRaw i s := by
  induction s with
  | nil => simp [lin,parityEvalRaw]
  | cons a s ih =>
    obtain ⟨r,k⟩ := a
    simp only [lin,map_add,ih,parityEvalRaw,List.map_cons,List.sum_cons]
    unfold pairing
    rw [Finsupp.liftAddHom_apply_single]
    by_cases h : quick i.val r <;> simp [h]

theorem vanish_parity (s : Chain) (hs : supported faces6 s) (i : Fin 3) :
    pairing i (linMap relativeBoundary (lin s)) % 2 = 0 := by
  induction s with
  | nil => simp [lin]
  | cons a s ih =>
    obtain ⟨r,k⟩ := a
    have h := all_parityColumns r (hs (r,k) (by simp)) i
    rw [← pairing_raw] at h
    simp only [lin,map_add,lmap_single,map_zsmul]
    rw [Int.add_emod,ih (fun x hx => hs x (by simp [hx]))]
    have hh : (k • pairing i (lin (relativeBoundary r))) % 2 = 0 := by
      rw [zsmul_eq_mul,Int.mul_emod,h,mul_zero]
      rfl
    rw [hh]
    decide

def gens (i : Fin 3) : Vec := lin (z i.val)

theorem all_cycles (i : Fin 3) : supported faces5 (z i.val) ∧
    linMap relativeBoundary (gens i) = 0 := by
  refine ⟨zValid i,?_⟩
  have h := agrees_vec (zCycle i)
  simpa only [gens,lin_raw,lin] using h

theorem all_double_boundaries (i : Fin 3) :
    ∃ s : Chain, supported faces6 s ∧ linMap relativeBoundary (lin s) = (2:ℤ) • gens i := by
  refine ⟨w i.val,wValid i,?_⟩
  have h := agrees_vec (wBounds i)
  simpa only [gens,lin_raw,lin_scale] using h

theorem parity_lincomb (d : Fin 3 → ℤ) (i : Fin 3) :
    pairing i (∑ j : Fin 3,d j • gens j) % 2 = d i % 2 := by
  have hp (j : Fin 3) : pairing i (gens j) % 2 = (if i=j then 1 else 0) := by
    rw [gens,pairing_raw]
    exact pairing_matrix i j
  rw [Fin.sum_univ_three]
  simp only [map_add,map_zsmul,zsmul_eq_mul]
  change ((d 0 * pairing i (gens 0) + d 1 * pairing i (gens 1)) +
    d 2 * pairing i (gens 2)) % 2 = d i % 2
  -- Reduce each of the three integer products modulo two before selecting its diagonal term.
  have hm (j : Fin 3) : (d j * pairing i (gens j)) % 2 =
      (if i=j then d j % 2 else 0) := by
    rw [Int.mul_emod,hp]
    by_cases h : i=j <;> simp [h,Int.emod_emod]
  rw [Int.add_emod,Int.add_emod (d 0 * pairing i (gens 0)) (d 1 * pairing i (gens 1)),hm,hm,hm]
  fin_cases i <;> simp [Int.emod_emod]

/-- The three relative classes have exact order two and are jointly independent.
A linear combination that is a relative boundary has every coefficient even. -/
theorem three_independent_two_torsion :
    (∀ i : Fin 3, supported faces5 (z i.val) ∧ linMap relativeBoundary (gens i) = 0) ∧
    (∀ i : Fin 3, ∃ s : Chain, supported faces6 s ∧
      linMap relativeBoundary (lin s) = (2:ℤ) • gens i) ∧
    (∀ (d : Fin 3 → ℤ) (s : Chain), supported faces6 s →
      linMap relativeBoundary (lin s) = ∑ j : Fin 3,d j • gens j →
      ∀ i : Fin 3, d i % 2=0) := by
  refine ⟨all_cycles,all_double_boundaries,?_⟩
  intro d s hs h i
  have hv := vanish_parity s hs i
  rwa [h,parity_lincomb] at hv

end TripleCycle
#print axioms TripleCycle.three_independent_two_torsion
