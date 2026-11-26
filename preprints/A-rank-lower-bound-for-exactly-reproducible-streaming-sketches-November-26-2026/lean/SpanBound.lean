import Collision
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
open Finset
set_option maxHeartbeats 1000000
namespace CanonicalSketch
variable {K : Type*} [Fintype K]

def intReal (x : K→ℤ) : K→ℝ := fun i => x i
noncomputable def realL1 (x : K→ℝ) : ℝ := ∑ i, |x i|
noncomputable def evalReal (q x : K→ℝ) : ℝ := ∑ i, q i*x i

def Lspan (L : AddSubgroup (K→ℤ)) : Submodule ℝ (K→ℝ) :=
  Submodule.span ℝ (Set.range fun z : L => intReal z)

lemma realL1_smul (a : ℝ) (x : K→ℝ) :
    realL1 (a • x)= |a| *realL1 x := by
  simp [realL1,abs_mul,Finset.mul_sum]

lemma evalReal_smul (q : K→ℝ) (a : ℝ) (x : K→ℝ) :
    evalReal q (a•x)=a*evalReal q x := by
  simp [evalReal,Finset.mul_sum,mul_left_comm]

lemma continuous_evalReal (q : K→ℝ) : Continuous (evalReal q) := by
  unfold evalReal
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma continuous_realL1 : Continuous (realL1 (K:=K)) := by
  unfold realL1
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).abs

lemma rational_combo {J : Type*} [Fintype J] (L : AddSubgroup (K→ℤ))
    (v : J → L) (q : K→ℝ) (eps : ℝ)
    (h : ∀ z ∈ L, |evalInt q z| ≤ eps*intL1 z) (a : J→ℚ) :
    let x := ∑ j, (a j:ℝ) • intReal (v j)
    |evalReal q x|≤eps*realL1 x := by
  classical
  dsimp
  let D : ℕ := ∏ i, (a i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (a i).den_pos)
  let c (j : J) : ℤ := ((∏ i ∈ Finset.univ.erase j, (a i).den : ℕ) : ℤ) * (a j).num
  have hc (j : J) : (c j:ℝ)=(D:ℝ)*(a j:ℝ) := by
    have hh : (∏ i ∈ Finset.univ.erase j, (a i).den) * (a j).den = D :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ j)
    have hd : ((a j).den:ℝ)≠0 := by exact_mod_cast (a j).den_nz
    have hfrac : (a j:ℝ) = ((a j).num:ℝ)/((a j).den:ℝ) := by
      exact Rat.cast_def _
    rw [hfrac,←mul_div_assoc]
    apply (eq_div_iff hd).mpr
    simp only [c,Int.cast_mul,Int.cast_natCast]
    push_cast [← hh]
    ring
  let w : K→ℤ := ∑ j, c j • (v j : K→ℤ)
  have hw : w∈L := L.sum_mem (fun j _ => L.zsmul_mem (v j).property (c j))
  have he : intReal w = (D:ℝ) • (∑ j, (a j:ℝ) • intReal (v j)) := by
    funext i
    simp only [intReal,w,Finset.sum_apply,Int.cast_sum,Pi.smul_apply,zsmul_eq_mul,
      Pi.mul_apply,Pi.intCast_apply,Int.cast_id,Int.cast_mul,smul_eq_mul,Finset.mul_sum]
    try simp_rw [hc]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hb := h w hw
  change |evalReal q (intReal w)|≤eps*realL1 (intReal w) at hb
  rw [he,evalReal_smul,realL1_smul,abs_mul,abs_of_nonneg (show 0 ≤ (D:ℝ) by positivity)] at hb
  rw [mul_left_comm eps] at hb
  exact le_of_mul_le_mul_left hb (by exact_mod_cast hD)

theorem real_span_bound (L : AddSubgroup (K→ℤ)) (q : K→ℝ) (eps : ℝ)
    (h : ∀ z ∈ L, |evalInt q z| ≤ eps*intL1 z) (x : K→ℝ) (hx : x ∈ Lspan L) :
    |evalReal q x|≤eps*realL1 x := by
  classical
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let v (j : c.support) : L := j
  have E : (∑ j : c.support, c (v j) • intReal (v j)) = x := by
    rw [Finset.univ_eq_attach]
    change (∑ j ∈ c.support.attach, c (j:L) • intReal (j:L)) = x
    exact (Finset.sum_attach c.support (fun z : L => c z • intReal (z:K→ℤ))).trans hc
  rw [← E]
  have H : DenseRange (fun a : c.support→ℚ => fun j => (a j:ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  let F (a : c.support→ℝ) : K→ℝ := ∑ j, a j • intReal (v j:K→ℤ)
  have hcF : Continuous F := by
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).smul continuous_const
  exact H.induction_on (p := fun a => |evalReal q (F a)|≤eps*realL1 (F a))
    (fun j => c (v j))
    (isClosed_le ((continuous_evalReal q).comp hcF).abs
      (continuous_const.mul (continuous_realL1.comp hcF)))
    (rational_combo L v q eps h)

#print axioms real_span_bound
end CanonicalSketch
