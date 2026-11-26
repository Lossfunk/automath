import NoferiniBlock
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Rank
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

open Polynomial Matrix Finset
open scoped BigOperators Polynomial Matrix

namespace ToeplitzResidues
variable {F : Type*} [Field F]

theorem edgeMinor (H : F[X]) (R C c b : ℕ)
    (h0 : H.coeff 0 = 1) (hb : H.coeff b = 1)
    (hdeg : H.natDegree = b)
    (hedge : c = 0 ∨ c = b ∨ c + C ≤ R) :
    ∃ (row : Fin (min R C) → Fin R) (col : Fin (min R C) → Fin C),
      ((toeplitz H c).submatrix row col).det = 1 := by
  let left : Fin (min R C) → Fin R := fun i => ⟨i.val, i.isLt.trans_le (min_le_left R C)⟩
  let right : Fin (min R C) → Fin C := fun i => ⟨i.val, i.isLt.trans_le (min_le_right R C)⟩
  rcases hedge with hc | hc | hc
  · refine ⟨left, right, ?_⟩
    rw [Matrix.det_of_upperTriangular]
    · simp [left, right, toeplitz, gamma, hc, h0]
    · intro i j hij
      change i.val > j.val at hij
      have hneg : ¬ 0 ≤ (j.val : ℤ) - i.val := by omega
      subst c
      change gamma H ((j.val : ℤ) - i.val + (0:ℤ)) = 0
      rw [add_zero, gamma, if_neg hneg]
  · refine ⟨left, right, ?_⟩
    rw [Matrix.det_of_lowerTriangular]
    · simp [left, right, toeplitz, gamma, hc, hb]
    · intro i j hij
      change j.val > i.val at hij
      have hh : (b : ℤ) < (j.val : ℤ) - i.val + b := by omega
      have hn : 0 ≤ (j.val : ℤ) - i.val + b := by omega
      have hz : b < ((j.val : ℤ) - i.val + b).toNat := by omega
      subst c
      change gamma H ((j.val : ℤ) - i.val + b) = 0
      rw [gamma, if_pos hn]
      apply coeff_eq_zero_of_natDegree_lt
      rwa [hdeg]
  · let shifted : Fin (min R C) → Fin R := fun i =>
      ⟨i.val+c, by have hi := i.isLt.trans_le (min_le_right R C); omega⟩
    refine ⟨shifted, right, ?_⟩
    have hshift (i j : Fin (min R C)) :
        ((toeplitz H c).submatrix shifted right) i j =
          gamma H ((j.val : ℤ) - i.val) := by
      change gamma H ((j.val : ℤ) - ((i.val+c : ℕ) : ℤ) + c) = _
      congr 1
      omega
    rw [Matrix.det_of_upperTriangular]
    · simp only [hshift, sub_self, gamma, le_refl, if_pos, Int.toNat_zero, h0, Finset.prod_const_one]
    · intro i j hij
      change i.val > j.val at hij
      have hneg : ¬ 0 ≤ (j.val : ℤ) - i.val := by omega
      rw [hshift, gamma, if_neg hneg]

theorem rkBlockUnitMinorOutside (m n d L k : ℕ) (hmn : m ≤ n)
    (hb : L*d < k) (hk : k < m+n)
    (hout : ¬ (max n (L*d)+1 ≤ k ∧ k < m+min n (L*d))) :
    ∃ (row : Fin (min (uSize m n (k-L*d)) (uSize m n k)) → Fin (uSize m n (k-L*d)))
      (col : Fin (min (uSize m n (k-L*d)) (uSize m n k)) → Fin (uSize m n k)),
      ((rkBlock (F:=F) m n d L k).submatrix row col).det = 1 := by
  let b := L*d
  let H : F[X] := (geom (d+1))^L
  have hdeg : H.natDegree = b := geom_power_deg (by omega : 0 < d+1) L
  have hmonic : H.Monic := (monic_geom_sum_X (by omega : d+1 ≠ 0)).pow L
  have h0 : H.coeff 0 = 1 := by
    change (((geom (d+1) : F[X])^L).coeff 0) = 1
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero,
      coeff_geom, if_pos (by omega : 0 < d+1), one_pow]
  have hbcoeff : H.coeff b = 1 := by rw [← hdeg, ← leadingCoeff, hmonic]
  change ∃ row col, ((toeplitz H (offset n b k)).submatrix row col).det = 1
  apply edgeMinor H _ _ _ b h0 hbcoeff hdeg
  by_cases hfirst : k ≤ n
  · left
    simp [offset, Nat.sub_eq_zero_of_le hfirst]
  right
  by_cases hlast : n+b ≤ k
  · left
    unfold offset
    omega
  right
  have hC : uSize m n k = m+n-k := uSize_after hmn (by omega)
  have hR : uSize m n (k-b) = m := by
    rw [uSize_before (by omega)]
    dsimp [b] at *
    omega
  rw [hC,hR]
  unfold offset
  omega


theorem rkBlockFullRankOutside (m n d L k : ℕ) (hmn : m ≤ n)
    (hb : L*d < k) (hk : k < m+n)
    (hout : ¬ (max n (L*d)+1 ≤ k ∧ k < m+min n (L*d))) :
    (rkBlock (F:=F) m n d L k).rank = min (uSize m n (k-L*d)) (uSize m n k) := by
  let A := rkBlock (F:=F) m n d L k
  obtain ⟨r,c,h⟩ := rkBlockUnitMinorOutside (F:=F) m n d L k hmn hb hk hout
  have hunit : IsUnit ((A.submatrix r c).det) := by rw [h]; exact isUnit_one
  have hsmall := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hunit)
  rw [Fintype.card_fin] at hsmall
  have hl : A.eRank ≤ (↑(uSize m n k) : ℕ∞) := by
    simpa using A.eRank_le_card_width
  have hfinite : A.eRank ≠ ⊤ := fun htop => by simp [htop] at hl
  have hle : (A.submatrix r c).rank ≤ A.rank := by
    simpa using ENat.toNat_le_toNat (A.eRank_submatrix_le r c) hfinite
  exact le_antisymm (le_min A.rank_le_height A.rank_le_width) (hsmall ▸ hle)

#print axioms rkBlockFullRankOutside
#print axioms edgeMinor
#print axioms rkBlockUnitMinorOutside
end ToeplitzResidues

namespace ToeplitzResidues
open Finset

def triangularU (m n k : ℕ) := min m (min k (m+n-k))
def narrowOffset (n b k : ℕ) := min b (k-n)
def sideLo (n b : ℕ) := max n b + 1
def sideHi (m n b : ℕ) := m + min n b

theorem fullOrMirrorZero (m n b k : ℕ) (hmn : m ≤ n) (hb : b < k)
    (hk : k < m+n) (hout : ¬ (sideLo n b ≤ k ∧ k < sideHi m n b)) :
    narrowOffset n b k = 0 ∨
    narrowOffset n b (m+n+b-k) = 0 := by
  unfold narrowOffset sideLo sideHi at *
  omega

theorem candidateCount (m n b : ℕ) :
    sideHi m n b - sideLo n b = m - (n-b) - (b-n) - 1 := by
  unfold sideHi sideLo
  omega

theorem minOfBlockSizes (m n b k : ℕ) (hb : b ≤ k) (hk : k ≤ m+n) :
    min (triangularU m n k) (triangularU m n (k-b)) =
      min m (min (k-b) (m+n-k)) := by
  unfold triangularU
  omega

theorem minOfShiftedBlockSizes (m n b t : ℕ) (hb : b ≤ m+n) :
    min (triangularU m n (b+t)) (triangularU m n t) =
      min m (min t (m+n-b-t)) := by
  unfold triangularU
  omega

theorem levelsAux (M h : ℕ) (hle : 2*h ≤ M) :
    (∑ j ∈ range h, (M-2*j-1)) = h*(M-h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih (by omega)]
    have ha : M-h = M-(h+1)+1 := by omega
    have hb : M-(h+1) = (M-2*h-1)+h := by omega
    rw [ha, Nat.mul_add, Nat.mul_one]
    change h*(M-(h+1))+h+(M-2*h-1) = (h+1)*(M-(h+1))
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem baseline (m M : ℕ) :
    let h := min m (M/2)
    (∑ t ∈ range M, min m (min t (M-t))) = h*(M-h) := by
  let h := min m (M/2)
  have hh : 2*h ≤ M := by dsimp [h]; omega
  have eval (t : ℕ) : min m (min t (M-t)) =
      ∑ j ∈ range h, if j<t ∧ j<M-t then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    rw [← Finset.card_eq_sum_ones]
    have eq : (range h).filter (fun j => j<t ∧ j<M-t) =
        range (min m (min t (M-t))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      dsimp [h]
      omega
    rw [eq, card_range]
  change (∑ t ∈ range M, min m (min t (M-t))) = h*(M-h)
  simp_rw [eval]
  rw [Finset.sum_comm]
  convert levelsAux M h hh using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_filter]
  rw [← Finset.card_eq_sum_ones]
  have eq : (range M).filter (fun t => j<t ∧ j<M-t) = Icc (j+1) (M-j-1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    simp only [Finset.mem_range] at hj
    omega
  rw [eq, Nat.card_Icc]
  omega

#print axioms fullOrMirrorZero
#print axioms candidateCount
#print axioms minOfShiftedBlockSizes
#print axioms baseline

theorem sumBlockCap (m n b : ℕ) (hb : b < m+n) :
    let M := m+n-b
    let h := min m (M/2)
    (∑ k ∈ Ico (b+1) (m+n), min (uSize m n (k-b)) (uSize m n k)) = h*(M-h) := by
  let M := m+n-b
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hsum := baseline m M
  change _ = min m (M/2) * (M - min m (M/2))
  rw [← hsum, ← Nat.Ico_zero_eq_range]
  rw [← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) hM]
  have hs : (∑ x ∈ Ico 0 1, min m (min x (M-x))) = 0 := by simp
  rw [hs, zero_add]
  have hshift : (∑ i ∈ Ico (1+b) (M+b), min (uSize m n (i-b)) (uSize m n i)) =
      ∑ i ∈ Ico 1 M, min (uSize m n (i+b-b)) (uSize m n (i+b)) :=
    by simpa only [Nat.add_comm b] using
      (Finset.sum_Ico_add (fun i => min (uSize m n (i-b)) (uSize m n i)) 1 M b).symm
  rw [show b+1=1+b by omega, show m+n=M+b by dsimp [M]; omega]
  rw [hshift]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Nat.add_sub_cancel]
  rw [show i+b=b+i by omega]
  simpa only [min_comm, triangularU, M] using minOfShiftedBlockSizes m n b i (by omega)

#print axioms sumBlockCap
noncomputable def rankDefect {F : Type*} [Field F] (m n d L k : ℕ) : ℕ :=
  min (uSize m n (k-L*d)) (uSize m n k) - (rkBlock (F:=F) m n d L k).rank

theorem sparseRankSum {F : Type*} [Field F] (m n d L : ℕ) (hmn : m ≤ n)
    (hb : L*d < m+n) :
    let b := L*d
    let M := m+n-b
    let h := min m (M/2)
    (∑ k ∈ Ico (b+1) (m+n), (rkBlock (F:=F) m n d L k).rank) =
      h*(M-h) - ∑ k ∈ Ico (sideLo n b) (sideHi m n b), rankDefect (F:=F) m n d L k := by
  let b := L*d
  let M := m+n-b
  let h := min m (M/2)
  let I := Ico (b+1) (m+n)
  let J := Ico (sideLo n b) (sideHi m n b)
  let R (k : ℕ) := (rkBlock (F:=F) m n d L k).rank
  let C (k : ℕ) := min (uSize m n (k-b)) (uSize m n k)
  let D (k : ℕ) := rankDefect (F:=F) m n d L k
  change (∑ k ∈ I, R k) = h*(M-h) - ∑ k ∈ J, D k
  have hc (k : ℕ) : R k ≤ C k := le_min
    (rkBlock (F:=F) m n d L k).rank_le_height (rkBlock (F:=F) m n d L k).rank_le_width
  have hd (k : ℕ) : R k + D k = C k := Nat.add_sub_of_le (hc k)
  have hj : J ⊆ I := by
    intro k hk
    simp only [I,J,sideLo,sideHi,mem_Ico] at *
    omega
  have heq : (∑ k ∈ J, D k) = ∑ k ∈ I, D k := by
    apply Finset.sum_subset hj
    intro k hk hnk
    simp only [I,J,sideLo,sideHi,mem_Ico] at hk hnk
    have hf := rkBlockFullRankOutside (F:=F) m n d L k hmn (by omega) hk.2 hnk
    exact Nat.sub_eq_zero_of_le (le_of_eq hf.symm)
  rw [heq, ← sumBlockCap m n b hb]
  change (∑ k ∈ I, R k) = (∑ k ∈ I, C k) - ∑ k ∈ I, D k
  have hself : (∑ k ∈ I, R k) + (∑ k ∈ I, D k) = ∑ k ∈ I, C k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact hd k
  omega

#print axioms sparseRankSum
theorem candidateCoeffIndex (m n b k : ℕ) (hmn : m ≤ n)
    (hk : k ∈ Ico (sideLo n b) (sideHi m n b)) (i : ℕ)
    (j : Fin (uSize m n k)) :
    offset n b k = k-n ∧
    (j.val : ℤ) - i + (offset n b k : ℤ) < m := by
  simp only [sideLo, sideHi, mem_Ico] at hk
  have hC : uSize m n k = m+n-k := uSize_after hmn (by omega)
  have hj := j.isLt
  have hj' := hj.trans_le hC.le
  unfold offset
  omega

theorem sumBlockCapAffine (m n b : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hb : b ≤ n-m+1) :
    (∑ k ∈ Ico (b+1) (m+n), min (uSize m n (k-b)) (uSize m n k)) = m*(n-b) := by
  have hb' : b < m+n := by omega
  rw [sumBlockCap m n b hb']
  by_cases h : b ≤ n-m
  · have hh : min m ((m+n-b)/2) = m := by exact min_eq_left (by omega)
    rw [hh, show m+n-b-m = n-b by omega]
  · have hh : min m ((m+n-b)/2) = m-1 := by omega
    rw [hh, show m+n-b-(m-1) = m by omega, show n-b = m-1 by omega]
    exact Nat.mul_comm _ _

theorem lowPowerRanksAffine {F : Type*} [Field F] (m n d L : ℕ)
    (hm : 0 < m) (hmn : m ≤ n) (hb : L*d ≤ n-m+1) :
    (∑ k ∈ Ico (L*d+1) (m+n), (rkBlock (F:=F) m n d L k).rank) =
      m*(n-L*d) := by
  rw [← sumBlockCapAffine m n (L*d) hm hmn hb]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [mem_Ico] at hk
  apply rkBlockFullRankOutside (F:=F) m n d L k hmn (by omega) hk.2
  omega

#print axioms candidateCoeffIndex
#print axioms lowPowerRanksAffine
noncomputable def blockPowerRank {F : Type*} [Field F] (m n d L : ℕ) : ℕ :=
  ∑ k ∈ Ico (L*d+1) (m+n), (rkBlock (F:=F) m n d L k).rank

theorem blockPowerRankHigh {F : Type*} [Field F] (m n d L : ℕ)
    (hb : m+n ≤ L*d+1) : blockPowerRank (F:=F) m n d L = 0 := by
  simp [blockPowerRank, Finset.Ico_eq_empty_of_le hb]

theorem jordanSecondDifferenceOutside {F : Type*} [Field F]
    (m n d L : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hL : 0 < L)
    (hout : (L+1)*d ≤ n-m+1 ∨ m+n ≤ (L-1)*d+1) :
    (blockPowerRank (F:=F) m n d (L-1) : ℤ) -
      2 * (blockPowerRank (F:=F) m n d L : ℤ) + 
      (blockPowerRank (F:=F) m n d (L+1) : ℤ) = 0 := by
  have hprev : (L-1)*d+d = L*d := by
    calc (L-1)*d+d = (L-1+1)*d := by ring
         _ = L*d := by rw [show L-1+1=L by omega]
  have hnext : (L+1)*d = L*d+d := by rw [Nat.add_mul, one_mul]
  rcases hout with hl | hh
  · have e1 : blockPowerRank (F:=F) m n d (L-1) = m*(n-(L-1)*d) :=
      lowPowerRanksAffine _ _ _ _ hm hmn (by omega)
    have e2 : blockPowerRank (F:=F) m n d L = m*(n-L*d) :=
      lowPowerRanksAffine _ _ _ _ hm hmn (by omega)
    have e3 : blockPowerRank (F:=F) m n d (L+1) = m*(n-(L+1)*d) :=
      lowPowerRanksAffine _ _ _ _ hm hmn hl
    rw [e1,e2,e3]
    have hd1 : (n-(L-1)*d) + (n-(L+1)*d) = 2*(n-L*d) := by omega
    have hd2 : (m*(n-(L-1)*d)) + (m*(n-(L+1)*d)) = 2*(m*(n-L*d)) := by
      rw [← Nat.mul_add, hd1]
      ring
    have hz : ((m*(n-(L-1)*d) : ℕ) : ℤ) + ↑(m*(n-(L+1)*d)) = 2*↑(m*(n-L*d)) := by
      exact_mod_cast hd2
    omega
  · have e1 := blockPowerRankHigh (F:=F) m n d (L-1) hh
    have e2 := blockPowerRankHigh (F:=F) m n d L (by omega)
    have e3 := blockPowerRankHigh (F:=F) m n d (L+1) (by omega)
    simp [e1,e2,e3]

#print axioms jordanSecondDifferenceOutside
end ToeplitzResidues
