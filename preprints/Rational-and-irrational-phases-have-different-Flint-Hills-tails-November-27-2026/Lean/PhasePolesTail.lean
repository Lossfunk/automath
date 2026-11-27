import PhaseLocal
import FinitePoles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Real.Irrational
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace FlintHills

noncomputable def phasePoles (β : ℝ) (N : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range N).biUnion fun k =>
    (Finset.range (k+1)).image fun a : ℕ => ((a:ℝ)+β) / ((k+1:ℕ):ℝ)

theorem phasePoles_subset {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) (N : ℕ)
    {a : ℝ} (ha : a∈phasePoles β N) : a∈Ioo (0:ℝ) 1 := by
  classical
  simp only [phasePoles,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range] at ha
  obtain ⟨k,_,m,hm,rfl⟩ := ha
  have hmk : m≤k := by omega
  have hR : (m:ℝ)≤(k:ℝ) := by exact_mod_cast hmk
  refine ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) hb.1) (by positivity),?_⟩
  rw [div_lt_one (by positivity),Nat.cast_add,Nat.cast_one]
  linarith [hb.2]

theorem zeroPhase_iff {a β : ℝ} {n : ℕ} :
    Real.sin (Real.pi*((n:ℝ)*a-β))=0 ↔ ∃ m : ℤ, (n:ℝ)*a-β=m := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp h
    exact ⟨m,mul_left_cancel₀ Real.pi_ne_zero (by simpa only [mul_comm (m:ℝ) Real.pi] using hm.symm)⟩
  · rintro ⟨m,hm⟩
    apply Real.sin_eq_zero_iff.mpr
    exact ⟨m,by rw [hm,mul_comm]⟩

theorem mem_phasePoles_of_sine_zero {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) {N k : ℕ}
    (hk : k<N) {a : ℝ} (ha : a∈Icc (0:ℝ) 1)
    (hs : Real.sin (Real.pi * (((k+1:ℕ):ℝ)*a-β))=0) : a∈phasePoles β N := by
  classical
  obtain ⟨m,hm⟩ := zeroPhase_iff.mp hs
  have ha0 : (0:ℝ)≤((k+1:ℕ):ℝ)*a := mul_nonneg (by positivity) ha.1
  have ha1 : ((k+1:ℕ):ℝ)*a≤((k+1:ℕ):ℝ) := by
    simpa using mul_le_mul_of_nonneg_left ha.2 (show (0:ℝ)≤((k+1:ℕ):ℝ) by positivity)
  have hm0 : (0:ℤ)≤m := by
    by_contra hn
    have hx : m≤ -1 := by omega
    have hy : (m:ℝ)≤ -1 := by exact_mod_cast hx
    linarith [hb.2]
  have hmk : m<(k+1:ℕ) := by
    exact_mod_cast (show (m:ℝ)<((k+1:ℕ):ℝ) by linarith [hb.1])
  have hmt : (m.toNat:ℤ)=m := Int.toNat_of_nonneg hm0
  have hmt' : (m.toNat:ℝ)=(m:ℝ) := by exact_mod_cast hmt
  have hmk' : m.toNat<k+1 := by omega
  simp only [phasePoles,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range]
  refine ⟨k,hk,m.toNat,hmk',?_⟩
  rw [hmt',div_eq_iff (by positivity)]
  linarith [mul_comm a (((k+1:ℕ):ℝ))]

theorem phasePrefix_nonneg (β s t : ℝ) (N : ℕ) (x : ℝ) :
    0 ≤ phasePrefix β s t N x := by
  exact Finset.sum_nonneg (fun k _ => by unfold phaseTerm; positivity)

theorem phasePrefixCoefficient_nonneg (β s t : ℝ) (N : ℕ) (a : ℝ) :
    0 ≤ phasePrefixCoefficient β s t N a := by
  unfold phasePrefixCoefficient
  apply Finset.sum_nonneg
  intro k _
  split <;> positivity

theorem phasePrefix_continuousOffPoles {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) (s t : ℝ) (N : ℕ) :
    ContinuousOn (phasePrefix β s t N) (Icc (0:ℝ) 1 \ (phasePoles β N : Set ℝ)) := by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  unfold phasePrefix
  change Tendsto _ (𝓝 a) _
  apply tendsto_finset_sum
  intro k hk
  have hz : Real.sin (Real.pi*(((k+1:ℕ):ℝ)*a-β)) ≠ 0 := by
    intro hh
    exact ha.2 (mem_phasePoles_of_sine_zero hb (Finset.mem_range.mp hk) ha.1 hh)
  have hC : Continuous (fun x : ℝ => |Real.sin (Real.pi*(((k+1:ℕ):ℝ)*x-β))|) := by fun_prop
  have h₁ := (hC.continuousAt (x := a)).rpow_const (p := -t)
    (Or.inl (abs_ne_zero.mpr hz))
  exact (continuousAt_const.mul h₁).tendsto

/-- The exact finite sine-prefix tail for all positive pole exponents. -/
theorem phase_prefix_tail {β : ℝ} (hb : β∈Ioo (0:ℝ) 1) (s : ℝ) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    Tendsto
      (fun u : ℝ => u ^ (1/t) *
        ((volume.restrict (Icc (0:ℝ) 1)) {x | u < phasePrefix β s t N x}).toReal)
      atTop (𝓝 (∑ a ∈ phasePoles β N, poleSides a *
        (phasePrefixCoefficient β s t N a) ^ (1/t))) := by
  let P := phasePoles β N
  let F := phasePrefix β s t N
  let c := phasePrefixCoefficient β s t N
  have hp : 0 < (1:ℝ)/t := one_div_pos.mpr ht
  have hl (a : ℝ) (_ : a ∈ P) : Tendsto (fun x : ℝ => |x-a| * (F x)^(1/t))
      (𝓝[≠] a) (𝓝 ((c a)^(1/t))) := by
    have hh := ((continuousAt_id.rpow_const (p := 1/t) (Or.inr hp.le)).tendsto.comp
      (phasePrefix_local_tendsto β s ht N a))
    apply hh.congr
    intro x
    change (|x-a| ^ t * F x) ^ (1/t) = _
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (phasePrefix_nonneg β s t N x),
      ← Real.rpow_mul (abs_nonneg _), show t*(1/t)=1 by field_simp, Real.rpow_one]
  have hC : ContinuousOn (fun x : ℝ => (F x)^(1/t)) (Icc (0:ℝ) 1 \ (P : Set ℝ)) :=
    (phasePrefix_continuousOffPoles hb s t N).rpow_const (fun _ _ => Or.inr hp.le)
  have h := (finite_poles_from_local P (fun x => (F x)^(1/t)) (fun a => (c a)^(1/t))
    (fun _ ha => (phasePoles_subset hb N ha).1.le |> fun hl => ⟨hl,(phasePoles_subset hb N ha).2.le⟩)
    (fun a _ => Real.rpow_nonneg (phasePrefixCoefficient_nonneg β s t N a) _)
    hl hC).comp (tendsto_rpow_atTop hp)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  change u^(1/t) * (volume ((Icc (0:ℝ) 1 \ (P:Set ℝ)) ∩ {x | u^(1/t) < (F x)^(1/t)})).toReal = _
  rw [Measure.restrict_apply' measurableSet_Icc, inter_comm {x | u < phasePrefix β s t N x}]
  have heq : ((Icc (0:ℝ) 1 \ (P:Set ℝ)) ∩ {x | u^(1/t) < (F x)^(1/t)}) =
      (Icc (0:ℝ) 1 ∩ {x | u < F x}) \ (P : Set ℝ) := by
    ext x
    simp only [mem_inter_iff,mem_diff,mem_setOf_eq,
      Real.rpow_lt_rpow_iff hu (show 0 ≤ F x from phasePrefix_nonneg β s t N x) hp]
    tauto
  rw [heq,measure_diff_null (P.finite_toSet.countable.measure_zero _)]

#print axioms phase_prefix_tail
end FlintHills
