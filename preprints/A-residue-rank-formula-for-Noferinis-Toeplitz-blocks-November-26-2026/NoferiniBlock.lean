import RankIdentity

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues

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

variable {F : Type*} [Field F] [CharZero F]

/-- Noferini Definition 4.10, with a zero-based coefficient index. -/
noncomputable def rkBlock (m n d L k : ℕ) :
    Matrix (Fin (uSize m n (k-L*d))) (Fin (uSize m n k)) F :=
  toeplitz ((geom (d+1))^L) (offset n (L*d) k)

theorem noferini_block_nullity
    (m n d L k : ℕ) (hmn : m≤n) (hlo : L*d<k) (hhi : k<m+n) :
    let R := uSize m n (k-L*d)
    let C := uSize m n k
    let c := offset n (L*d) k
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin (rkBlock (F:=F) m n d L k))) =
      (∑ r : Fin (d+1), ((fiber (positions (d+1) L R C c) (d+1) r).card-L)) +
        (L - Module.finrank F (jointAnnihilator (F:=F) (positions (d+1) L R C c) (d+1) L)) := by
  exact toeplitz_nullity_residue_rank _ _ _ _ _ (by omega) (paper_window_fits hmn hlo hhi)

#print axioms noferini_block_nullity
end ToeplitzResidues
