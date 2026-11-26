import SineLocal
import FinitePoles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

noncomputable def prefixPoles (N : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range N).biUnion fun k =>
    (Finset.range (k+2)).image fun a : ℕ => (a:ℝ) / ((k+1:ℕ):ℝ)

theorem prefixPoles_subset (N : ℕ) {a : ℝ} (ha : a ∈ prefixPoles N) :
    a ∈ Icc (0:ℝ) 1 := by
  classical
  simp only [prefixPoles,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range] at ha
  obtain ⟨k,_,m,hm,rfl⟩ := ha
  have hmk : m ≤ k+1 := by omega
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hmk)⟩

theorem mem_prefixPoles_of_sine_zero {N k : ℕ} (hk : k < N) {a : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1)
    (hs : Real.sin (Real.pi * (((k+1:ℕ):ℝ)*a)) = 0) : a ∈ prefixPoles N := by
  classical
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp hs
  have he : (((k+1:ℕ):ℝ)*a) = (m:ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    simpa only [mul_comm (m:ℝ) Real.pi] using hm.symm
  have hm0 : (0:ℤ) ≤ m := by
    exact_mod_cast (he ▸ mul_nonneg (by positivity) ha.1)
  have hmk' : (m:ℝ) ≤ ((k+1:ℕ):ℝ) := by
    rw [← he]
    simpa using mul_le_mul_of_nonneg_left ha.2 (show (0:ℝ)≤((k+1:ℕ):ℝ) by positivity)
  have hmk : m ≤ ((k+1:ℕ):ℤ) := by exact_mod_cast hmk'
  have hmt : (m.toNat:ℤ)=m := Int.toNat_of_nonneg hm0
  have hmt' : (m.toNat:ℝ)=(m:ℝ) := by exact_mod_cast hmt
  have hmk'' : m.toNat < k+2 := by omega
  simp only [prefixPoles,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range]
  refine ⟨k,hk,m.toNat,hmk'', ?_⟩
  rw [hmt', div_eq_iff (by positivity)]
  linarith [mul_comm a (((k+1:ℕ):ℝ))]

theorem sinePrefix_nonneg (s t : ℝ) (N : ℕ) (x : ℝ) :
    0 ≤ sinePrefix s t N x := by
  exact Finset.sum_nonneg (fun k _ => sineTerm_nonneg s t (k+1) x)

theorem prefixPoleCoefficient_nonneg (s t : ℝ) (N : ℕ) (a : ℝ) :
    0 ≤ prefixPoleCoefficient s t N a := by
  unfold prefixPoleCoefficient
  apply Finset.sum_nonneg
  intro k _
  split <;> positivity

theorem sinePrefix_continuousOffPoles (s t : ℝ) (N : ℕ) :
    ContinuousOn (sinePrefix s t N) (Icc (0:ℝ) 1 \ (prefixPoles N : Set ℝ)) := by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  unfold sinePrefix
  change Tendsto _ (𝓝 a) _
  apply tendsto_finset_sum
  intro k hk
  have hz : Real.sin (Real.pi*(((k+1:ℕ):ℝ)*a)) ≠ 0 := by
    intro hh
    exact ha.2 (mem_prefixPoles_of_sine_zero (Finset.mem_range.mp hk) ha.1 hh)
  have hC : Continuous (fun x : ℝ => |Real.sin (Real.pi*(((k+1:ℕ):ℝ)*x))|) := by fun_prop
  have h₁ := (hC.continuousAt (x := a)).rpow_const (p := -t)
    (Or.inl (abs_ne_zero.mpr hz))
  exact (continuousAt_const.mul h₁).tendsto

/-- The exact finite sine-prefix tail for all positive pole exponents. -/
theorem sine_prefix_tail (s : ℝ) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    Tendsto
      (fun u : ℝ => u ^ (1/t) *
        ((volume.restrict (Icc (0:ℝ) 1)) {x | u < sinePrefix s t N x}).toReal)
      atTop (𝓝 (∑ a ∈ prefixPoles N, poleSides a *
        (prefixPoleCoefficient s t N a) ^ (1/t))) := by
  let P := prefixPoles N
  let F := sinePrefix s t N
  let c := prefixPoleCoefficient s t N
  have hp : 0 < (1:ℝ)/t := one_div_pos.mpr ht
  have hl (a : ℝ) (_ : a ∈ P) : Tendsto (fun x : ℝ => |x-a| * (F x)^(1/t))
      (𝓝[≠] a) (𝓝 ((c a)^(1/t))) := by
    have hh := ((continuousAt_id.rpow_const (p := 1/t) (Or.inr hp.le)).tendsto.comp
      (sinePrefix_local_tendsto s ht N a))
    apply hh.congr
    intro x
    change (|x-a| ^ t * F x) ^ (1/t) = _
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (sinePrefix_nonneg s t N x),
      ← Real.rpow_mul (abs_nonneg _), show t*(1/t)=1 by field_simp, Real.rpow_one]
  have hC : ContinuousOn (fun x : ℝ => (F x)^(1/t)) (Icc (0:ℝ) 1 \ (P : Set ℝ)) :=
    (sinePrefix_continuousOffPoles s t N).rpow_const (fun _ _ => Or.inr hp.le)
  have h := (finite_poles_from_local P (fun x => (F x)^(1/t)) (fun a => (c a)^(1/t))
    (fun _ ha => prefixPoles_subset N ha)
    (fun a _ => Real.rpow_nonneg (prefixPoleCoefficient_nonneg s t N a) _)
    hl hC).comp (tendsto_rpow_atTop hp)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  change u^(1/t) * (volume ((Icc (0:ℝ) 1 \ (P:Set ℝ)) ∩ {x | u^(1/t) < (F x)^(1/t)})).toReal = _
  rw [Measure.restrict_apply' measurableSet_Icc, inter_comm {x | u < sinePrefix s t N x}]
  have heq : ((Icc (0:ℝ) 1 \ (P:Set ℝ)) ∩ {x | u^(1/t) < (F x)^(1/t)}) =
      (Icc (0:ℝ) 1 ∩ {x | u < F x}) \ (P : Set ℝ) := by
    ext x
    simp only [mem_inter_iff,mem_diff,mem_setOf_eq,
      Real.rpow_lt_rpow_iff hu (show 0 ≤ F x from sinePrefix_nonneg s t N x) hp]
    tauto
  rw [heq,measure_diff_null (P.finite_toSet.countable.measure_zero _)]

#print axioms sine_prefix_tail
end FlintHills
