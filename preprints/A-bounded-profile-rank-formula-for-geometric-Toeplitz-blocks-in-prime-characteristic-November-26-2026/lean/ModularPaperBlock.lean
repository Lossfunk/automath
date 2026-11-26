import ModularRank

open Polynomial Finset ToeplitzResidues
open scoped Polynomial BigOperators Matrix
namespace ModularToeplitz
def uSize (m n k : ℕ) : ℕ := min m (min k (m+n-k))
def offset (n B k : ℕ) : ℕ := min B (k-n)

lemma uSize_le (m n k : ℕ) : uSize m n k ≤ m := min_le_left _ _

lemma uSize_before {m n k : ℕ} (hn : k≤n) : uSize m n k = min m k := by
  unfold uSize
  by_cases h : k ≤ m
  · rw [min_eq_left (show k≤m+n-k by omega)]
  · have hm : m ≤ k := by omega
    rw [min_eq_left hm, min_eq_left (le_min hm (by omega))]

lemma uSize_after {m n k : ℕ} (hmn : m ≤ n) (hk : n≤k) :
    uSize m n k = m+n-k := by
  unfold uSize
  have hm : m+n-k≤m := by omega
  have hx : m+n-k≤k := hm.trans (hmn.trans hk)
  rw [min_eq_right hx, min_eq_right hm]

theorem paper_window_fits {m n B k : ℕ} (hmn : m≤n) (hlo : B<k) (hhi : k<m+n) :
    uSize m n (k-B) ≤ offset n B k + uSize m n k := by
  by_cases hp : k ≤ n
  · have h' : k-B ≤ n := by omega
    rw [uSize_before hp,uSize_before h',offset,Nat.sub_eq_zero_of_le hp,_root_.min_zero,zero_add]
    exact min_le_min_left _ (by omega)
  · have hp' : n≤k := by omega
    rw [uSize_after hmn hp',offset]
    by_cases ha : k-n≤B
    · rw [min_eq_right ha,show k-n+(m+n-k)=m by omega]
      exact uSize_le _ _ _
    · have hq : n≤k-B := by omega
      rw [min_eq_left (by omega : B≤k-n),uSize_after hmn hq]
      omega

variable {F : Type*} [Field F]

/-- Noferini, Definition 4.10, instantiated over the input field. The paper
uses characteristic zero in other stages, not in defining this matrix. -/
noncomputable def modularBlock (m n D L k : ℕ) :
    Matrix (Fin (uSize m n (k-L*(D-1)))) (Fin (uSize m n k)) F :=
  toeplitz ((geom D)^L) (offset n (L*(D-1)) k)

theorem noferini_modular_rank {p : ℕ} [Fact p.Prime] [CharP F p]
    (m n e a L k : ℕ) (he : 0<e) (hn : (e:F) ≠ 0)
    (hmn : m ≤ n) (hlo : L*(e*p^a-1)<k) (hhi : k<m+n) :
    let D := e*p^a
    let R := uSize m n (k-L*(D-1))
    let C := uSize m n k
    let c := offset n (L*(D-1)) k
    let S := positions D L R C c
    Module.finrank F (LinearMap.range (Matrix.mulVecLin (modularBlock (F:=F) m n D L k))) =
      C - ((∑ i : Fin e × Fin (p^a), Module.finrank F (LinearMap.ker (locLin (F:=F) S L i))) +
        Module.finrank F (compatible (locLin (F:=F) S L)
          (fun i : Fin e × Fin (p^a) => parameterLin i.2))) := by
  intro D R C c S
  have hR : R≤c+C := paper_window_fits hmn hlo hhi
  have h := modular_nullity (p:=p) e a L R C c he hn hR
  have H := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin (modularBlock (F:=F) m n D L k))
  change _ = ((∑ i : Fin e × Fin (p^a), Module.finrank F (LinearMap.ker (locLin (F:=F) S L i))) + Module.finrank F (compatible (locLin (F:=F) S L) (fun i : Fin e × Fin (p^a) => parameterLin i.2))) at h
  change _ + Module.finrank F (LinearMap.ker (Matrix.mulVecLin
    (toeplitz (R:=R) (C:=C) ((geom D : F[X])^L) c))) = _ at H
  rw [h, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at H
  omega

#print axioms noferini_modular_rank
end ModularToeplitz
