import RobustD
open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation
open RobustD

variable {J : Type*} [Fintype J] [DecidableEq J]

lemma strict_upper_one {B : Matrix J J ℝ} (hB : B.PosDef) (hne : B≠1) :
    Real.log B.det < B.trace - Fintype.card J := by
  have hE : ∃ i, hB.1.eigenvalues i≠1 := by
    by_contra! H
    apply hne
    have h : hB.1.eigenvalues = fun _ => 1 := funext H
    have hU := unitary.coe_mul_star_self hB.1.eigenvectorUnitary
    rw [← hU]
    simpa [RCLike.ofReal_real_eq_id,h,Matrix.diagonal_one,star_eq_conjTranspose]
      using hB.1.spectral_theorem
  obtain ⟨i,hi⟩ := hE
  rw [logdet_eigen hB, trace_eigen hB.1]
  have hs := Finset.sum_lt_sum (s := Finset.univ) (fun j _ =>
    Real.log_le_sub_one_of_pos (hB.eigenvalues_pos j))
    ⟨i,Finset.mem_univ _,Real.log_lt_sub_one_of_pos (hB.eigenvalues_pos i) hi⟩
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ] using hs

lemma strict_tangent {M B : Matrix J J ℝ} (hM : M.PosDef) (hB : B.PosDef) (hne : B≠M) :
    Real.log B.det - Real.log M.det < (M⁻¹*B).trace - Fintype.card J := by
  obtain ⟨S,hS,hu,hw⟩ := exists_whitener hM
  have hd := (isUnit_iff_isUnit_det S).mp hu
  have hW : (S * B * S).PosDef := by
    simpa only [hS.eq] using hB.conjTranspose_mul_mul_same
      (B := S) (mulVec_injective_iff_isUnit.mpr hu)
  have hne' : S * B * S ≠ 1 := by
    intro h
    apply hne
    have e : S * B * S = S * M * S := h.trans hw.symm
    have ee := congrArg (fun T : Matrix J J ℝ => S⁻¹ * T * S⁻¹) e
    simpa only [←Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hd,
      Matrix.nonsing_inv_mul_cancel_left _ _ hd] using ee
  have hSS : S*S=M⁻¹ := by
    have hM' := (isUnit_iff_isUnit_det M).mp hM.isUnit
    have hSM : S*M=S⁻¹ := by
      rw [←Matrix.mul_nonsing_inv_cancel_right S (S*M) hd, hw, Matrix.one_mul]
    have hz : (S*S)*M=1 := by
      rw [Matrix.mul_assoc,hSM,Matrix.mul_nonsing_inv S hd]
    rw [←Matrix.mul_nonsing_inv_cancel_right _ (S*S) hM',hz,Matrix.one_mul]
  have h := strict_upper_one hW hne'
  rwa [logdet_whiten hM hB hw, Matrix.trace_mul_cycle,hSS] at h

end FinalistSeparation
