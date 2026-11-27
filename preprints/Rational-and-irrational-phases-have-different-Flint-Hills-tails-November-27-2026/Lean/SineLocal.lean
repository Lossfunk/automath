import GridTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Set
open scoped Topology

namespace FlintHills

/-- At a zero, the absolute sine has linear growth with coefficient π n. -/
theorem normalized_abs_sine_tendsto (n : ℕ) {a : ℝ}
    (ha : Real.sin (Real.pi*((n:ℝ)*a)) = 0) :
    Tendsto (fun x : ℝ => |Real.sin (Real.pi*((n:ℝ)*x))| / |x-a|)
      (𝓝[≠] a) (𝓝 (Real.pi*(n:ℝ))) := by
  have hlin : HasDerivAt (fun x : ℝ => Real.pi*((n:ℝ)*x)) (Real.pi*(n:ℝ)) a := by
    simpa using ((hasDerivAt_id a).const_mul (n:ℝ)).const_mul Real.pi
  have hder := (Real.hasDerivAt_sin (Real.pi*((n:ℝ)*a))).comp a hlin
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hder).abs
  have hcos := Real.sin_eq_zero_iff_cos_eq.mp ha
  have hval : |Real.cos (Real.pi*((n:ℝ)*a))*(Real.pi*(n:ℝ))| = Real.pi*(n:ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi*(n:ℝ))]
    rcases hcos with h|h <;> simp [h]
  rw [hval] at hsl
  simpa only [Function.comp_def, slope_fun_def_field, ha, sub_zero, abs_div] using hsl

/-- Coefficient of the pole of a single term at a point where its sine vanishes. -/
theorem sineTerm_pole (s t : ℝ) (n : ℕ) (hn : 0 < n) {a : ℝ}
    (ha : Real.sin (Real.pi*((n:ℝ)*a)) = 0) :
    Tendsto (fun x : ℝ => |x-a|^t * sineTerm s t n x) (𝓝[≠] a)
      (𝓝 ((n:ℝ)^(-s) * (Real.pi*(n:ℝ))^(-t))) := by
  have hh := normalized_abs_sine_tendsto n ha
  have hpos : (0:ℝ) < Real.pi*(n:ℝ) := mul_pos Real.pi_pos (by exact_mod_cast hn)
  have ht := ((continuousAt_id.rpow_const (p := -t) (Or.inl hpos.ne')).tendsto.comp hh).const_mul ((n:ℝ)^(-s))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({a} : Set ℝ)ᶜ)] with x hx
  have hxd : 0 < |x-a| := abs_pos.mpr (sub_ne_zero.mpr (by simpa using hx))
  change (n:ℝ)^(-s) * (|Real.sin (Real.pi*((n:ℝ)*x))| / |x-a|)^(-t) =
    |x-a|^t * sineTerm s t n x
  rw [Real.div_rpow (abs_nonneg _) hxd.le, Real.rpow_neg hxd.le, div_inv_eq_mul, sineTerm]
  ring

/-- A single term with no pole makes zero contribution to the scaled local limit. -/
theorem sineTerm_regular (s : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) {a : ℝ}
    (ha : Real.sin (Real.pi*((n:ℝ)*a)) ≠ 0) :
    Tendsto (fun x : ℝ => |x-a|^t * sineTerm s t n x) (𝓝[≠] a) (𝓝 0) := by
  have hC : Continuous (fun x : ℝ => |Real.sin (Real.pi*((n:ℝ)*x))|) := by fun_prop
  have h₁ := (hC.continuousAt (x := a)).rpow_const (p := -t)
    (Or.inl (by exact abs_ne_zero.mpr ha))
  have h₂ : ContinuousAt (sineTerm s t n) a := continuousAt_const.mul h₁
  have hcont : Continuous (fun x : ℝ => |x-a|) := by fun_prop
  have h₃ := (hcont.continuousAt (x := a)).rpow_const (p := t) (Or.inr ht.le)
  have h := (h₃.mul h₂).tendsto.mono_left (nhdsWithin_le_nhds (s := ({a} : Set ℝ)ᶜ))
  simpa only [sub_self, abs_zero, Real.zero_rpow ht.ne', zero_mul] using h

#print axioms sineTerm_pole
#print axioms sineTerm_regular

open scoped BigOperators

noncomputable def sinePrefix (s t : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, sineTerm s t (k+1) x

noncomputable def prefixPoleCoefficient (s t : ℝ) (N : ℕ) (a : ℝ) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range N,
    if Real.sin (Real.pi * (((k+1:ℕ):ℝ)*a)) = 0 then
      (((k+1:ℕ):ℝ)^(-s)) * (Real.pi*((k+1:ℕ):ℝ))^(-t) else 0

/-- Exact local coefficient at any point for a finite truncation. Each term
contributes its residue only if that term has a pole at the point. -/
theorem sinePrefix_local_tendsto (s : ℝ) {t : ℝ} (ht : 0 < t) (N : ℕ) (a : ℝ) :
    Tendsto (fun x : ℝ => |x-a|^t * sinePrefix s t N x) (𝓝[≠] a)
      (𝓝 (prefixPoleCoefficient s t N a)) := by
  classical
  simp only [sinePrefix, prefixPoleCoefficient, Finset.mul_sum]
  apply tendsto_finset_sum
  intro k _
  split_ifs with h
  · exact sineTerm_pole s t _ (Nat.succ_pos k) h
  · exact sineTerm_regular s ht _ h

#print axioms sinePrefix_local_tendsto
end FlintHills
