import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Irrational
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open Filter Topology BigOperators

namespace HarmonicSine

/-- For nonnegative arrays, convergence in each column to a nonsummable limit
forces divergence of the row totals. This is the Fatou step of the written proof. -/
theorem rows_tendsto_atTop {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ n m, 0 ≤ f n m) (hs : ∀ n, Summable (f n))
    (hg : ∀ m, 0 ≤ g m) (hl : ∀ m, Tendsto (fun n => f n m) atTop (𝓝 (g m)))
    (hn : ¬ Summable g) :
    Tendsto (fun n => ∑' m, f n m) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg hg).1 hn
  obtain ⟨k, hk⟩ := (tendsto_atTop.1 hdiv (b + 1)).exists
  have hfin : Tendsto (fun n => ∑ m ∈ Finset.range k, f n m)
      atTop (𝓝 (∑ m ∈ Finset.range k, g m)) :=
    tendsto_finset_sum _ (fun m _ => hl m)
  have he := hfin.eventually (eventually_gt_nhds (show b < ∑ m ∈ Finset.range k, g m by linarith))
  filter_upwards [he] with n h
  exact h.le.trans ((hs n).sum_le_tsum (Finset.range k) (fun m _ => hf n m))

/-- A version of the convergence/divergence split used after the Fourier
expansion. The hypotheses keep the analytic estimates visible. -/
theorem row_limit_cases {f : ℕ → ℕ → ℝ} {g err : ℕ → ℝ}
    (hf : ∀ n m, 0 ≤ f n m) (hs : ∀ n, Summable (f n))
    (hg : ∀ m, 0 ≤ g m) (he : Summable err)
    (hbound : ∀ n m, f n m ≤ g m + err m)
    (hl : ∀ m, Tendsto (fun n => f n m) atTop (𝓝 (g m))) :
    (Summable g → Tendsto (fun n => ∑' m, f n m) atTop (𝓝 (∑' m, g m))) ∧
    (¬ Summable g → Tendsto (fun n => ∑' m, f n m) atTop atTop) := by
  constructor
  · intro h
    refine tendsto_tsum_of_dominated_convergence (h.add he) hl ?_
    exact Eventually.of_forall fun n m => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hf n m)] using hbound n m
  · exact rows_tendsto_atTop hf hs hg hl

/-- The logical divergence step after an affine change of sign. -/
theorem affine_row_limit_cases {f : ℕ → ℕ → ℝ} {g err : ℕ → ℝ}
    {a c : ℝ} (ha : 0 < a)
    (hf : ∀ n m, 0 ≤ f n m) (hs : ∀ n, Summable (f n))
    (hg : ∀ m, 0 ≤ g m) (he : Summable err)
    (hbound : ∀ n m, f n m ≤ g m + err m)
    (hl : ∀ m, Tendsto (fun n => f n m) atTop (𝓝 (g m))) :
    ((∃ L : ℝ, Tendsto (fun n => c - a * ∑' m, f n m) atTop (𝓝 L)) ↔ Summable g) ∧
    (Summable g → Tendsto (fun n => c - a * ∑' m, f n m)
      atTop (𝓝 (c - a * ∑' m, g m))) ∧
    (¬ Summable g → Tendsto (fun n => c - a * ∑' m, f n m) atTop atBot) := by
  have h := row_limit_cases hf hs hg he hbound hl
  have h₁ (hsg : Summable g) : Tendsto (fun n => c - a * ∑' m, f n m)
      atTop (𝓝 (c - a * ∑' m, g m)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (h.1 hsg))
  have h₂ (hng : ¬ Summable g) : Tendsto (fun n => c - a * ∑' m, f n m) atTop atBot := by
    refine tendsto_atBot.2 (fun b => ?_)
    have hpos : Tendsto (fun n => a * ∑' m, f n m) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos ha).2 (h.2 hng)
    filter_upwards [tendsto_atTop.1 hpos (c - b)] with n hn
    linarith
  refine ⟨⟨?_, fun hsg => ⟨_, h₁ hsg⟩⟩, h₁, h₂⟩
  rintro ⟨L, hL⟩
  by_contra hn
  exact not_tendsto_nhds_of_tendsto_atBot (h₂ hn) L hL

/-- The quadratic estimate used in the initial part of the cosine sum. -/
theorem cosine_quadratic (t : ℝ) : 0 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ t^2 / 2 := by
  refine ⟨sub_nonneg.mpr (Real.cos_le_one t), ?_⟩
  linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

/-- Explicit initial-segment estimate behind the uniform cosine bound. -/
theorem cosine_initial_segment (y : ℝ) (K : ℕ) :
    0 ≤ (∑ k ∈ Finset.range K,
      (1 - Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y)) / ((k + 1 : ℕ) : ℝ)) ∧
    (∑ k ∈ Finset.range K,
      (1 - Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y)) / ((k + 1 : ℕ) : ℝ)) ≤
      2 * Real.pi^2 * y^2 * ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun k _ => div_nonneg (cosine_quadratic _).1 (by positivity)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    apply (div_le_iff₀ hk).2
    calc
      _ ≤ (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y)^2 / 2 := (cosine_quadratic _).2
      _ = _ := by ring

/-- The concrete uniform error in replacing the initial block by its harmonic sum. -/
theorem cosine_initial_segment_uniform (y : ℝ) (K : ℕ)
    (hK : (K : ℝ) * |y| ≤ 1) :
    (∑ k ∈ Finset.range K,
      (1 - Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y)) / ((k + 1 : ℕ) : ℝ)) ≤
      2 * Real.pi^2 := by
  have hsum : (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ)) ≤ (K : ℝ)^2 := by
    calc
      _ ≤ ∑ _k ∈ Finset.range K, (K : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hk)
      _ = _ := by simp [pow_two]
  have hnon : 0 ≤ (K : ℝ) * |y| := by positivity
  have hsquare : ((K : ℝ) * |y|)^2 ≤ 1 := by nlinarith
  have hprod : y^2 * (K : ℝ)^2 ≤ 1 := by
    simpa only [mul_pow, sq_abs, mul_comm] using hsquare
  calc
    _ ≤ 2 * Real.pi^2 * y^2 * ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) :=
      (cosine_initial_segment y K).2
    _ ≤ (2 * Real.pi^2 * y^2) * (K : ℝ)^2 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * Real.pi^2 * (y^2 * (K : ℝ)^2) := by ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * Real.pi^2 by positivity)

/-- Necessity of a sparse nonnegative criterion when its terms are bounded by
an injective subsequence of the full small-divisor series. -/
theorem summable_subsequence_test {f g : ℕ → ℝ} {q : ℕ → ℕ}
    (hf : Summable f) (hq : Function.Injective q)
    (hg : ∀ j, 0 ≤ g j) (hle : ∀ j, g j ≤ f (q j)) : Summable g := by
  have hs : Summable fun j => f (q j) := hf.comp_injective hq
  exact hs.of_nonneg_of_le hg hle

noncomputable def fourierWeight (m : ℕ) : ℝ :=
  1 / (4 * (((m + 1 : ℕ) : ℝ)^2) - 1)

theorem fourierWeight_pos (m : ℕ) : 0 < fourierWeight m := by
  unfold fourierWeight
  have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  apply one_div_pos.mpr
  nlinarith

/-- Absolute summability of the Fourier coefficient weights. -/
theorem summable_fourierWeight : Summable fourierWeight := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ)^2)) :=
    (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  have hs : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ)^2)) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℝ)^2)) 1).2 h
  refine hs.of_nonneg_of_le (fun m => (fourierWeight_pos m).le) (fun m => ?_)
  unfold fourierWeight
  have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

noncomputable def cosinePartial (y : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y) / ((k + 1 : ℕ) : ℝ)

theorem summable_weighted_cosinePartial (x : ℝ) (N : ℕ) :
    Summable (fun m => fourierWeight m * cosinePartial (((m + 1 : ℕ) : ℝ) * x) N) := by
  have hb (y : ℝ) : ‖cosinePartial y N‖ ≤ (N : ℝ) := by
    unfold cosinePartial
    calc
      _ ≤ ∑ k ∈ Finset.range N, ‖Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y) / ((k + 1 : ℕ) : ℝ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        have hp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
        exact (abs_le.2 ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩).trans hk
      _ = _ := by simp
  refine (summable_fourierWeight.mul_right (N : ℝ)).of_norm_bounded _ (fun m => ?_)
  rw [norm_mul, Real.norm_eq_abs (fourierWeight m), abs_of_pos (fourierWeight_pos m)]
  exact mul_le_mul_of_nonneg_left (hb _) (fourierWeight_pos m).le

noncomputable def centered (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (|Real.sin (Real.pi * ((k + 1 : ℕ) : ℝ) * x)| - 2 / Real.pi) /
      ((k + 1 : ℕ) : ℝ)

noncomputable def denominatorTest (x : ℝ) : ℕ → ℝ :=
  fun j => Real.log ((GenContFract.of x).dens (j + 1)) /
    ((GenContFract.of x).dens j)^2

noncomputable def logarithmicLimit (x : ℝ) : ℝ :=
  (4 / Real.pi) * ∑' m : ℕ,
    Real.log (2 * |Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)|) /
      (4 * (((m + 1 : ℕ) : ℝ)^2) - 1)

/-- The theorem's divergence claim in the exact special case of integer inputs. -/
theorem centered_integer_atBot (z : ℤ) : Tendsto (centered (z : ℝ)) atTop atBot := by
  have hs : ¬ Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
    intro h
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).1 h)
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) (fun _ => by positivity)).1 hs
  have hpos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hm := (tendsto_const_mul_atTop_of_pos hpos).2 h
  have heq (N : ℕ) : centered (z : ℝ) N =
      -(2 / Real.pi * ∑ k ∈ Finset.range N, 1 / ((k + 1 : ℕ) : ℝ)) := by
    rw [centered, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have harg : Real.pi * ((k + 1 : ℕ) : ℝ) * (z : ℝ) =
        ((((k + 1 : ℕ) : ℤ) * z : ℤ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_int_mul_pi, abs_zero, zero_sub]
    ring
  simpa only [← heq] using (tendsto_neg_atBot_iff.2 hm)

/-- Definition of the full verification target; this is a proposition, not a
proof. In particular this declaration asserts no theorem about sine sums. -/
def FullConvergenceClaim : Prop :=
  ∀ x : ℝ, Irrational x →
    ((∃ L : ℝ, Tendsto (centered x) atTop (𝓝 L)) ↔ Summable (denominatorTest x)) ∧
    (Summable (denominatorTest x) → Tendsto (centered x) atTop (𝓝 (logarithmicLimit x))) ∧
    (¬ Summable (denominatorTest x) → Tendsto (centered x) atTop atBot)

/-- Exact equivalence for a fixed x, from the Fourier identity, the two uniform
cosine estimates, the pointwise cosine limit, and the continued-fraction summability comparison.
All five inputs are proved below. -/
theorem exact_limit_of_analytic_inputs (x A B : ℝ)
    (hFourier : ∀ N, centered x N =
      -(4 / Real.pi) * ∑' m, fourierWeight m * cosinePartial (((m + 1 : ℕ) : ℝ) * x) N)
    (hLower : ∀ N m, -A ≤ cosinePartial (((m + 1 : ℕ) : ℝ) * x) N)
    (hUpper : ∀ N m, cosinePartial (((m + 1 : ℕ) : ℝ) * x) N ≤
      -Real.log (2 * |Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)|) + B)
    (hCosLimit : ∀ m : ℕ, Tendsto
      (cosinePartial (((m + 1 : ℕ) : ℝ) * x)) atTop
      (𝓝 (-Real.log (2 * |Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)|))))
    (hCF : Summable (fun m : ℕ => fourierWeight m *
      (-Real.log (2 * |Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)|) + A))
      ↔ Summable (denominatorTest x)) :
    ((∃ L : ℝ, Tendsto (centered x) atTop (𝓝 L)) ↔ Summable (denominatorTest x)) ∧
    (Summable (denominatorTest x) → Tendsto (centered x) atTop (𝓝 (logarithmicLimit x))) ∧
    (¬ Summable (denominatorTest x) → Tendsto (centered x) atTop atBot) := by
  let w := fourierWeight
  let C (N m : ℕ) := cosinePartial (((m + 1 : ℕ) : ℝ) * x) N
  let L (m : ℕ) := Real.log (2 * |Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)|)
  let f (N m : ℕ) := w m * (C N m + A)
  let g (m : ℕ) := w m * (-L m + A)
  let err (m : ℕ) := w m * B
  let a := 4 / Real.pi
  let c := a * (∑' m, w m * A)
  have hw (m) : 0 ≤ w m := (fourierWeight_pos m).le
  have hW : Summable w := summable_fourierWeight
  have hf (N m) : 0 ≤ f N m := mul_nonneg (hw m) (by dsimp [C]; linarith [hLower N m])
  have fs (N) : Summable (f N) := by
    simpa only [f, mul_add] using (summable_weighted_cosinePartial x N).add (hW.mul_right A)
  have hl (m) : Tendsto (fun N => f N m) atTop (𝓝 (g m)) := by
    exact tendsto_const_nhds.mul ((hCosLimit m).add tendsto_const_nhds)
  have hg (m) : 0 ≤ g m := ge_of_tendsto (hl m) (Eventually.of_forall (fun N => hf N m))
  have hb (N m) : f N m ≤ g m + err m := by
    dsimp [f, g, err]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw m)
    dsimp [C, L]
    linarith [hUpper N m]
  have hcases := affine_row_limit_cases (a := a) (c := c)
    (div_pos (by norm_num) Real.pi_pos) hf fs hg (hW.mul_right B) hb hl
  have heq : (fun N => c - a * ∑' m, f N m) = centered x := by
    funext N
    rw [hFourier]
    change a * (∑' m, w m * A) - a * (∑' m, w m * (C N m + A)) =
      -a * (∑' m, w m * C N m)
    have hc : Summable (fun m => w m * C N m) := summable_weighted_cosinePartial x N
    simp only [mul_add]
    rw [hc.tsum_add (hW.mul_right A)]
    ring
  rw [heq] at hcases
  refine ⟨hcases.1.trans hCF, ?_, fun h => hcases.2.2 (fun hg' => h (hCF.1 hg'))⟩
  intro h
  have hsg : Summable g := hCF.2 h
  have hlog : Summable (fun m => -(w m * L m)) := by
    convert hsg.sub (hW.mul_right A) using 1
    ext m
    dsimp [g]
    ring
  have hlim : c - a * (∑' m, g m) = logarithmicLimit x := by
    have hgeq : g = fun m => -(w m * L m) + w m * A := by
      funext m
      dsimp [g]
      ring
    have hterm (m) : w m * L m =
        Real.log (2 * |Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)|) /
          (4 * (((m + 1 : ℕ) : ℝ)^2) - 1) := by
      simp only [w, L, fourierWeight, div_eq_mul_inv, one_mul, mul_comm]
    rw [hgeq, hlog.tsum_add (hW.mul_right A), tsum_neg]
    dsimp [c, logarithmicLimit, a]
    simp_rw [hterm]
    ring
  rw [← hlim]
  exact hcases.2.1 hsg

#print axioms rows_tendsto_atTop
#print axioms row_limit_cases
#print axioms affine_row_limit_cases
#print axioms cosine_quadratic
#print axioms cosine_initial_segment
#print axioms cosine_initial_segment_uniform
#print axioms summable_subsequence_test
#print axioms summable_fourierWeight
#print axioms summable_weighted_cosinePartial
#print axioms centered_integer_atBot
#print axioms exact_limit_of_analytic_inputs

end HarmonicSine

namespace HarmonicSine

/-- The contribution away from very small divisors has a summable majorant. -/
theorem summable_log_regular_majorant :
    Summable (fun n : ℕ => Real.log (2 * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)^2) := by
  have h₁ : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3/2 : ℝ)) :=
    (Real.summable_one_div_nat_rpow (p := 3/2)).2 (by norm_num)
  have h₂ : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ (3/2 : ℝ))) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (3/2 : ℝ)) 1).2 h₁
  refine (h₂.mul_left 3).of_nonneg_of_le ?_ ?_
  · intro n
    have hm : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  · intro n
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    change Real.log (2 * m) / m^2 ≤ 3 * (1 / m ^ (3/2 : ℝ))
    have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hp : 0 < m := by linarith
    have hsqrt : 0 < m ^ (1/2 : ℝ) := Real.rpow_pos_of_pos hp _
    have hbig : 1 ≤ m ^ (1/2 : ℝ) := Real.one_le_rpow hm (by norm_num)
    have hlog : Real.log m ≤ 2 * m ^ (1/2 : ℝ) - 2 := by
      have ht := Real.log_le_sub_one_of_pos hsqrt
      rw [Real.log_rpow hp] at ht
      linarith
    have ht : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hsum : Real.log (2 * m) ≤ 3 * m ^ (1/2 : ℝ) := by
      rw [Real.log_mul (by norm_num) hp.ne']
      linarith
    calc
      _ ≤ (3 * m ^ (1/2 : ℝ)) / m^2 := div_le_div_of_nonneg_right hsum (by positivity)
      _ = _ := by
        have hpow : m^2 = m ^ (1/2 : ℝ) * m ^ (3/2 : ℝ) := by
          rw [← Real.rpow_add hp, show (1/2 : ℝ) + 3/2 = 2 by norm_num, Real.rpow_two]
        rw [hpow]
        field_simp [hsqrt.ne', (Real.rpow_pos_of_pos hp (3/2 : ℝ)).ne']
        ring

/-- Nonnegative products provide a summable dominating series on the two indices. -/
theorem summable_nonneg_product {f g : ℕ → ℝ}
    (hf : Summable f) (hg : Summable g) (hf₀ : ∀ j, 0 ≤ f j) (hg₀ : ∀ k, 0 ≤ g k) :
    Summable (fun p : ℕ × ℕ => f p.1 * g p.2) := by
  refine (summable_prod_of_nonneg (fun p => mul_nonneg (hf₀ p.1) (hg₀ p.2))).2 ⟨?_, ?_⟩
  · intro j
    exact hg.mul_left (f j)
  · simp only [hg.tsum_mul_left]
    exact hf.mul_right _

/-- Proves summability by using a one-index majorant in the regular branch
and an injective embedding into two indices in the exceptional branch. -/
theorem summable_cutoff_product {a b f g : ℕ → ℝ} {regular : ℕ → Prop}
    (ha : ∀ m, 0 ≤ a m) (hb : Summable b) (hb₀ : ∀ m, 0 ≤ b m)
    (hreg : ∀ m, regular m → a m ≤ b m)
    (hf : Summable f) (hg : Summable g) (hf₀ : ∀ j, 0 ≤ f j) (hg₀ : ∀ k, 0 ≤ g k)
    (e : {m : ℕ // ¬ regular m} → ℕ × ℕ) (he : Function.Injective e)
    (hrare : ∀ m : {m : ℕ // ¬ regular m}, a m ≤ f (e m).1 * g (e m).2) :
    Summable a := by
  classical
  let s : Set ℕ := {m | ¬ regular m}
  have hx₀ := (summable_nonneg_product hf hg hf₀ hg₀).comp_injective he
  have hx : Summable (fun m : s => a m) :=
    hx₀.of_nonneg_of_le (fun m => ha m) hrare
  have hix : Summable (s.indicator a) := summable_subtype_iff_indicator.mp hx
  refine (hb.add hix).of_nonneg_of_le ha (fun m => ?_)
  by_cases hm : regular m
  · have hs : m ∉ s := fun h => h hm
    rw [Set.indicator_of_not_mem hs, add_zero]
    exact hreg m hm
  · have hs : m ∈ s := hm
    rw [Set.indicator_of_mem hs]
    exact le_add_of_nonneg_left (hb₀ m)

/-- Comparison of the logarithmic singularity with log distance. -/
theorem log_sine_distance_bound (d : ℝ) (hd : 0 < d) (hhalf : d ≤ 1/2) :
    Real.log 4 ≤ Real.log (2 * Real.sin (Real.pi * d)) + Real.log (1 / d) ∧
    Real.log (2 * Real.sin (Real.pi * d)) + Real.log (1 / d) ≤ Real.log (2 * Real.pi) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have ht : 0 ≤ Real.pi * d := by positivity
  have hu : Real.pi * d ≤ Real.pi / 2 := by
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hhalf hp.le
  have hlo : 2 * d ≤ Real.sin (Real.pi * d) := by
    have h := Real.mul_le_sin ht hu
    rw [show 2 / Real.pi * (Real.pi * d) = 2 * d by field_simp [hp.ne']; ring] at h
    exact h
  have hhi := Real.sin_le ht
  have hsin : 0 < 2 * Real.sin (Real.pi * d) := by linarith
  have hinv : 0 < 1 / d := by positivity
  rw [← Real.log_mul hsin.ne' hinv.ne']
  have he : 2 * Real.sin (Real.pi * d) * (1 / d) = (2 * Real.sin (Real.pi * d)) / d := by ring
  rw [he]
  constructor
  · apply Real.log_le_log (by norm_num)
    exact (le_div_iff₀ hd).2 (by linarith)
  · apply Real.log_le_log (div_pos hsin hd)
    exact (div_le_iff₀ hd).2 (by linarith)

/-- The error of damping a kth term at a radius in [0,1]. -/
theorem one_sub_pow_le_mul (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℕ) :
    1 - r^k ≤ (k : ℝ) * (1-r) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hp : r^k ≤ 1 := pow_le_one₀ hr₀ hr₁
      have hm := mul_le_mul_of_nonneg_right hp (sub_nonneg.2 hr₁)
      rw [pow_succ, Nat.cast_succ]
      nlinarith

noncomputable def complexPartial (z : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range N, z^(k+1) / ((k + 1 : ℕ) : ℂ)

/-- Damping the truncated logarithm series to the disk has a uniform error bound. -/
theorem complexPartial_damping (z : ℂ) (r : ℝ) (N : ℕ)
    (hz : ‖z‖ ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ‖complexPartial z N - complexPartial ((r : ℂ) * z) N‖ ≤ (N : ℝ) * (1-r) := by
  unfold complexPartial
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range N,
        ‖z^(k+1) / ((k + 1 : ℕ) : ℂ) - ((r : ℂ) * z)^(k+1) / ((k + 1 : ℕ) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, (1-r) := by
      apply Finset.sum_le_sum
      intro k _
      have hn : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
      have hrp : r^(k+1) ≤ 1 := pow_le_one₀ hr₀ hr₁
      have hz' : ‖z‖^(k+1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      rw [← sub_div, mul_pow]
      have he : z^(k+1) - (r : ℂ)^(k+1) * z^(k+1) =
          ((1 - r^(k+1) : ℝ) : ℂ) * z^(k+1) := by push_cast; ring
      rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hrp), norm_pow, Complex.norm_natCast]
      apply (div_le_iff₀ hn).2
      calc
        _ ≤ (1-r^(k+1)) * 1 := mul_le_mul_of_nonneg_left hz' (sub_nonneg.2 hrp)
        _ ≤ _ := by
          rw [mul_one, mul_comm (1-r)]
          exact one_sub_pow_le_mul r hr₀ hr₁ (k+1)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem logTaylor_neg_eq (z : ℂ) (N : ℕ) :
    Complex.logTaylor (N+1) (-z) = -complexPartial z N := by
  rw [Complex.logTaylor, Finset.sum_range_succ', complexPartial, ← Finset.sum_neg_distrib]
  simp only [Nat.cast_zero, div_zero, add_zero, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  have hs : (-1 : ℂ) ^ (k + 1 + 1) * (-z) ^ (k+1) = -(z^(k+1)) := by
    rw [show -z = (-1 : ℂ) * z by ring, mul_pow, ← mul_assoc, ← pow_add]
    rw [show k+1+1+(k+1) = 2*(k+1)+1 by omega, pow_succ, pow_mul]
    norm_num
  rw [hs, neg_div]

/-- Uniform two-unit approximation by the real part of the damped logarithm. -/
theorem norm_complexPartial_add_log_le_two (z : ℂ) (N : ℕ)
    (hz : ‖z‖ = 1) :
    ‖complexPartial z N + Complex.log (1 - ((N : ℝ) / (N+1) : ℝ) * z)‖ ≤ 2 := by
  let r : ℝ := (N : ℝ) / (N+1)
  change ‖complexPartial z N + Complex.log (1 - (r : ℂ) * z)‖ ≤ 2
  have hN : 0 < (N : ℝ) + 1 := by positivity
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := (div_lt_one hN).2 (by linarith)
  have hdiff : 1-r = 1/((N : ℝ)+1) := by
    dsimp [r]
    field_simp [hN.ne']
  have hnorm : ‖-((r : ℂ) * z)‖ = r := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀, hz, mul_one]
  have hh : ‖complexPartial ((r : ℂ) * z) N + Complex.log (1 - (r : ℂ) * z)‖ ≤ 1 := by
    have ht := Complex.norm_log_sub_logTaylor_le N (hnorm.trans_lt hr₁)
    rw [hnorm, logTaylor_neg_eq, ← sub_eq_add_neg, sub_neg_eq_add] at ht
    rw [add_comm] at ht
    refine ht.trans ?_
    have he : (1-r)⁻¹ = (N : ℝ)+1 := by rw [hdiff, one_div, inv_inv]
    rw [he, mul_div_cancel_right₀ _ hN.ne']
    exact pow_le_one₀ hr₀ hr₁.le
  have hh' : ‖complexPartial z N - complexPartial ((r : ℂ) * z) N‖ ≤ 1 := by
    refine (complexPartial_damping z r N hz.le hr₀ hr₁.le).trans ?_
    rw [hdiff, mul_one_div]
    exact (div_le_one hN).2 (by linarith)
  have heq : complexPartial z N + Complex.log (1 - (r : ℂ) * z) =
      (complexPartial z N - complexPartial ((r : ℂ) * z) N) +
      (complexPartial ((r : ℂ) * z) N + Complex.log (1 - (r : ℂ) * z)) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans (by linarith)

/-- The exceptional branch really embeds into multiples of reduced
continued-fraction convergents (without appealing to second-kind best approximation). -/
theorem round_small_divisor_factor (x : ℝ) (m : ℕ) (hm : 0 < m)
    (hsmall : |(m : ℝ) * x - (round ((m : ℝ) * x) : ℝ)| < 1 / (2 * (m : ℝ))) :
    ∃ j k : ℕ, 0 < k ∧ m = k * (x.convergent j).den ∧
      |(m : ℝ) * x - (round ((m : ℝ) * x) : ℝ)| =
        (k : ℝ) * |((x.convergent j).den : ℝ) * x - ((x.convergent j).num : ℝ)| := by
  let a : ℤ := round ((m : ℝ) * x)
  let t : ℚ := Rat.divInt a (m : ℤ)
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have htDen : t.den ≤ m := by
    have hd : t.den ∣ m := Int.natCast_dvd_natCast.1 (Rat.den_dvd a (m : ℤ))
    exact Nat.le_of_dvd hm hd
  have htPos : (0 : ℝ) < (t.den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Rat.den_nz t)
  have hDen : (t.den : ℝ) ≤ (m : ℝ) := by exact_mod_cast htDen
  have hcast : (t : ℝ) = (a : ℝ) / (m : ℝ) := by
    dsimp [t]
    exact_mod_cast Rat.cast_divInt_of_ne_zero (α := ℝ) a (b := (m : ℤ)) (by exact_mod_cast hm.ne')
  have hEq : |x - (t : ℝ)| = |(m : ℝ) * x - (a : ℝ)| / (m : ℝ) := by
    rw [hcast, ← abs_of_pos hmp, ← abs_div]
    congr 1
    field_simp [hmp.ne']
    ring
  have hLeg : |x - (t : ℝ)| < 1 / (2 * (t.den : ℝ)^2) := by
    rw [hEq]
    calc
      _ < (1 / (2 * (m : ℝ))) / (m : ℝ) := div_lt_div_of_pos_right hsmall hmp
      _ = 1 / (2 * (m : ℝ)^2) := by rw [div_div]; ring
      _ ≤ _ := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
  obtain ⟨j, hj⟩ := Real.exists_convs_eq_rat hLeg
  rw [Real.convs_eq_convergent] at hj
  have hj' : x.convergent j = t := Rat.cast_injective (α := ℝ) hj
  obtain ⟨c, hcA, hcM⟩ := Rat.num_den_mk (Int.natCast_ne_zero.mpr hm.ne') (rfl : t = Rat.divInt a (m : ℤ))
  have hci : (0 : ℤ) < c := by
    have hd : (0 : ℤ) < (t.den : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (Rat.den_nz t)
    exact pos_of_mul_pos_left (by rw [← hcM]; exact_mod_cast hm) hd.le
  let k := c.toNat
  have hk : (k : ℤ) = c := Int.toNat_of_nonneg hci.le
  have hk0 : 0 < k := by exact_mod_cast (hk.symm ▸ hci)
  have hMZ : (m : ℤ) = (k : ℤ) * (t.den : ℤ) := by simpa only [hk] using hcM
  have hM : m = k * t.den := by exact_mod_cast hMZ
  refine ⟨j, k, hk0, by simpa [hj'] using hM, ?_⟩
  change |(m : ℝ) * x - (a : ℝ)| =
    (k : ℝ) * |((x.convergent j).den : ℝ) * x - ((x.convergent j).num : ℝ)|
  rw [hj']
  have hA : (a : ℝ) = (k : ℝ) * (t.num : ℝ) := by
    exact_mod_cast hcA.trans (by rw [hk])
  have hMr : (m : ℝ) = (k : ℝ) * (t.den : ℝ) := by exact_mod_cast hM
  rw [hMr, hA, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ))]

noncomputable def phase (y : ℝ) : ℂ := Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)

theorem norm_phase (y : ℝ) : ‖phase y‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem re_complexPartial_phase (y : ℝ) (N : ℕ) :
    (complexPartial (phase y) N).re = cosinePartial y N := by
  unfold complexPartial cosinePartial
  change Complex.reAddGroupHom _ = _
  rw [map_sum Complex.reAddGroupHom]
  apply Finset.sum_congr rfl
  intro k _
  change ((phase y)^(k+1) / ((k+1 : ℕ) : ℂ)).re = _
  have he : (phase y)^(k+1) = Complex.exp
      (((2 * Real.pi * ((k+1 : ℕ) : ℝ) * y : ℝ) : ℂ) * Complex.I) := by
    rw [phase, ← Complex.exp_nat_mul _ (k+1)]
    congr 1
    push_cast
    ring
  rw [he, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]

/-- Universal lower bound required by the signed Fatou argument. -/
theorem cosinePartial_uniform_lower (y : ℝ) (N : ℕ) :
    -(2 + Real.log (2 : ℝ)) ≤ cosinePartial y N := by
  let z := phase y
  let r : ℝ := (N : ℝ) / ((N : ℝ)+1)
  let u := 1 - (r : ℂ) * z
  have hz : ‖z‖ = 1 := norm_phase y
  have hN : 0 < (N : ℝ) + 1 := by positivity
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := (div_lt_one hN).2 (by linarith)
  have hnorm : ‖(r : ℂ) * z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀, hz, mul_one]
  have hu₀ : 0 < ‖u‖ := by
    apply norm_pos_iff.2
    intro he
    have h := congrArg (fun w : ℂ => ‖w‖) (sub_eq_zero.mp he)
    change ‖(1 : ℂ)‖ = ‖(r : ℂ) * z‖ at h
    rw [norm_one, hnorm] at h
    linarith
  have hu₂ : ‖u‖ ≤ 2 := by
    dsimp [u]
    exact (norm_sub_le _ _).trans (by rw [norm_one, hnorm]; linarith)
  have hlog := Real.log_le_log hu₀ hu₂
  have hb : ‖complexPartial z N + Complex.log u‖ ≤ 2 :=
    norm_complexPartial_add_log_le_two z N hz
  have hl := (abs_le.1 ((Complex.abs_re_le_norm _).trans hb)).1
  change -2 ≤ (complexPartial (phase y) N + Complex.log u).re at hl
  rw [Complex.add_re, Complex.log_re, re_complexPartial_phase] at hl
  linarith

theorem norm_damped_phase_sq (z : ℂ) (r : ℝ) (hz : ‖z‖ = 1) :
    ‖1 - (r : ℂ) * z‖^2 = (1-r)^2 + r * ‖1-z‖^2 := by
  have hs : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
    norm_num
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, zero_add, add_zero]
  nlinarith [congrArg (fun t : ℝ => r^2 * t) hs, congrArg (fun t : ℝ => r * t) hs]

/-- A uniform upper bound written in terms of the distance to the unit
circle's resonant point. A later lemma identifies that distance with absolute sine. -/
theorem cosinePartial_uniform_upper_phase (y : ℝ) (N : ℕ) (hN : 0 < N)
    (hy : phase y ≠ 1) :
    cosinePartial y N ≤ 2 + Real.log (2 : ℝ) - Real.log ‖1 - phase y‖ := by
  let z := phase y
  let r : ℝ := (N : ℝ) / ((N : ℝ)+1)
  let u := 1 - (r : ℂ) * z
  have hz : ‖z‖ = 1 := norm_phase y
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) + 1 := by positivity
  have hr : (1/2 : ℝ) ≤ r := by
    dsimp [r]
    apply (le_div_iff₀ hNp).2
    linarith
  have hd : 0 < ‖1-z‖ := norm_pos_iff.2 (sub_ne_zero.mpr (Ne.symm hy))
  have hsq := norm_damped_phase_sq z r hz
  have hquarter : (‖1-z‖/2)^2 ≤ ‖u‖^2 := by
    have hb := mul_le_mul_of_nonneg_right hr (sq_nonneg ‖1-z‖)
    change ‖u‖^2 = (1-r)^2 + r * ‖1-z‖^2 at hsq
    nlinarith [sq_nonneg (1-r), sq_nonneg ‖1-z‖]
  have hcompare : ‖1-z‖/2 ≤ ‖u‖ := by
    have H := sq_le_sq.1 hquarter
    simpa only [abs_of_nonneg (by positivity : 0 ≤ ‖1-z‖/2), abs_of_nonneg (norm_nonneg u)] using H
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ‖1-z‖/2) hcompare
  rw [Real.log_div hd.ne' (by norm_num)] at hlog
  have hb : ‖complexPartial z N + Complex.log u‖ ≤ 2 :=
    norm_complexPartial_add_log_le_two z N hz
  have hu := (abs_le.1 ((Complex.abs_re_le_norm _).trans hb)).2
  change (complexPartial (phase y) N + Complex.log u).re ≤ 2 at hu
  rw [Complex.add_re, Complex.log_re, re_complexPartial_phase] at hu
  change cosinePartial y N ≤ _
  change Real.log ‖1 - phase y‖ - Real.log (2 : ℝ) ≤ Real.log ‖u‖ at hlog
  linarith

theorem norm_one_sub_phase (y : ℝ) : ‖1 - phase y‖ = 2 * |Real.sin (Real.pi * y)| := by
  let z := phase y
  have hz : ‖z‖ = 1 := norm_phase y
  have hre : z.re = Real.cos (2 * (Real.pi * y)) := by
    dsimp [z, phase]
    rw [Complex.exp_ofReal_mul_I_re]
    ring_nf
  have htrig := Real.cos_two_mul (Real.pi * y)
  have hpc := Real.sin_sq_add_cos_sq (Real.pi * y)
  have hunit : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hs : ‖1-z‖^2 = (2 * |Real.sin (Real.pi * y)|)^2 := by
    rw [mul_pow, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    rw [hre] at hunit ⊢
    nlinarith
  have hh := sq_eq_sq_iff_eq_or_eq_neg.1 hs
  rcases hh with hh | hh
  · exact hh
  · have hleft : 0 ≤ ‖1-z‖ := norm_nonneg _
    have hright : 0 ≤ 2 * |Real.sin (Real.pi * y)| := by positivity
    change ‖1-z‖ = _
    linarith

/-- The uniform upper bound in the exact real notation of the main theorem. -/
theorem cosinePartial_uniform_upper (y : ℝ) (N : ℕ)
    (hy : Real.sin (Real.pi*y) ≠ 0) :
    cosinePartial y N ≤ -Real.log (2 * |Real.sin (Real.pi*y)|) + (2 + Real.log 2) := by
  have hp : phase y ≠ 1 := by
    intro h
    have he := norm_one_sub_phase y
    rw [h, sub_self, norm_zero] at he
    exact hy (abs_eq_zero.1 (by linarith : |Real.sin (Real.pi*y)| = 0))
  cases N with
  | zero =>
      have hA : (0 : ℝ) < 2 * |Real.sin (Real.pi*y)| := by positivity
      have hB : 2 * |Real.sin (Real.pi*y)| ≤ 2 := by
        calc
          _ = ‖1 - phase y‖ := (norm_one_sub_phase y).symm
          _ ≤ ‖(1 : ℂ)‖ + ‖phase y‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_one, norm_phase]; norm_num
      have hlog := Real.log_le_log hA hB
      simp [cosinePartial]
      linarith
  | succ N =>
      have hh := cosinePartial_uniform_upper_phase y (N+1) (Nat.succ_pos N) hp
      rw [norm_one_sub_phase] at hh
      linarith

#print axioms norm_one_sub_phase
#print axioms cosinePartial_uniform_upper
#print axioms norm_damped_phase_sq
#print axioms cosinePartial_uniform_upper_phase
#print axioms cosinePartial_uniform_lower
#print axioms round_small_divisor_factor
#print axioms logTaylor_neg_eq
#print axioms norm_complexPartial_add_log_le_two
#print axioms complexPartial_damping
#print axioms log_sine_distance_bound
#print axioms summable_log_regular_majorant
#print axioms summable_nonneg_product
#print axioms summable_cutoff_product

end HarmonicSine

namespace HarmonicSine
open Complex intervalIntegral

/-- A pointwise Taylor error bound for the unit circle away from the pole. -/
theorem norm_complexPartial_add_log_bound (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (n : ℕ) :
    ‖complexPartial z n + Complex.log (1-z)‖ ≤ (min 1 (1-z.re))⁻¹ / (n+1) := by
  have hzre : z.re < 1 := by
    have hle : z.re ≤ 1 := hz ▸ Complex.re_le_norm z
    refine lt_of_le_of_ne hle ?_
    intro he
    have hi := Complex.sq_norm_sub_sq_re z
    rw [hz, he] at hi
    have hz0 : z.im = 0 := by nlinarith
    exact hne (Complex.ext (by simpa using he) (by simpa using hz0))
  let c := min 1 (1-z.re)
  have hc : 0 < c := lt_min zero_lt_one (sub_pos.mpr hzre)
  let w := -z
  have hw : ‖w‖ = 1 := by simp [w, hz]
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : c ≤ (1 + t * w).re := by
    simp only [w, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, zero_mul, sub_zero, mul_neg, ← sub_eq_add_neg, Complex.sub_re]
    by_cases h : 0 ≤ z.re
    · exact (min_le_right _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) h])
    · exact (min_le_left _ _).trans (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 (le_of_not_ge h)])
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 1 + t*w ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (hc.trans_le (hseg t ht)))
  let f (u : ℂ) : ℂ := Complex.log (1 + u) - logTaylor (n + 1) u
  let f' (u : ℂ) : ℂ := (-u) ^ n * (1 + u)⁻¹
  have hd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (f' (0 + t*w)) (0 + t*w) := by
    intro t ht
    rw [zero_add]
    exact hasDerivAt_log_sub_logTaylor n (hs t ht)
  have hj : ContinuousOn (fun t : ℝ ↦ (1+t*w)⁻¹) (Set.Icc (0:ℝ) 1) :=
    continuousOn_one_add_mul_inv (by simpa using hs 1 ⟨zero_le_one, le_rfl⟩)
  have hcont : ContinuousOn (fun t : ℝ ↦ f' (0 + t*w)) (Set.Icc (0:ℝ) 1) := by
    simp only [f', zero_add]
    exact (Continuous.continuousOn (by fun_prop)).mul hj
  have H : f w = w * ∫ t in (0 : ℝ)..1, (-(t * w)) ^ n * (1 + t * w)⁻¹ := by
    convert (integral_unitInterval_deriv_eq_sub hcont hd).symm using 1
    · simp only [f, zero_add, add_zero, log_one, logTaylor_at_zero, sub_self, sub_zero]
    · simp only [f', add_zero, log_one, logTaylor_at_zero, sub_self, real_smul, zero_add,
        smul_eq_mul]
  have he : f w = complexPartial z n + Complex.log (1-z) := by
    simp [f, w, logTaylor_neg_eq, sub_eq_add_neg, add_comm]
  rw [← he, H, norm_mul, hw, one_mul]
  have hcn : ContinuousOn (fun t : ℝ ↦ (-(t*w)) ^ n * (1+t*w)⁻¹) (Set.Icc (0:ℝ) 1) :=
    (Continuous.continuousOn (by fun_prop)).mul hj
  have hi : IntervalIntegrable (fun t : ℝ ↦ ‖(-(t*w)) ^ n * (1+t*w)⁻¹‖)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hcn.norm
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖(-(t*w)) ^ n * (1+t*w)⁻¹‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, t ^ n * c⁻¹ := by
      apply intervalIntegral.integral_mono_on zero_le_one hi
        ((Continuous.intervalIntegrable (by fun_prop) 0 1).mul_const c⁻¹)
      intro t ht
      rw [norm_mul, norm_pow, norm_neg, norm_mul, hw, mul_one, Complex.norm_of_nonneg ht.1, norm_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ hc ((hseg t ht).trans (Complex.re_le_norm _))) (pow_nonneg ht.1 _)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      dsimp [c]
      ring

theorem cosinePartial_tendsto_log (y : ℝ) (hy : Real.sin (Real.pi * y) ≠ 0) :
    Tendsto (cosinePartial y) atTop (𝓝 (-Real.log (2 * |Real.sin (Real.pi * y)|))) := by
  have hne : phase y ≠ 1 := by
    intro h
    have h' := norm_one_sub_phase y
    rw [h, sub_self, norm_zero] at h'
    exact hy (abs_eq_zero.mp (by linarith : |Real.sin (Real.pi * y)| = 0))
  let c : ℝ := (min 1 (1-(phase y).re))⁻¹
  have hb (n : ℕ) :
      |cosinePartial y n + Real.log (2 * |Real.sin (Real.pi * y)|)| ≤ c / (n+1) := by
    have h := (Complex.abs_re_le_norm _).trans
      (norm_complexPartial_add_log_bound _ (norm_phase y) hne n)
    rwa [Complex.add_re, re_complexPartial_phase, Complex.log_re, norm_one_sub_phase] at h
  have hlim : Tendsto (fun n : ℕ => c / ((n : ℝ)+1)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => c / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n => dist_nonneg) (fun n => by simpa [Real.dist_eq, sub_neg_eq_add] using hb n) hlim

#print axioms norm_complexPartial_add_log_bound
#print axioms cosinePartial_tendsto_log
end HarmonicSine


open Complex intervalIntegral BigOperators
namespace HarmonicSine

noncomputable def sineAbs (x : ℝ) : ℂ := (↑|Real.sin (Real.pi*x)| : ℂ)

theorem sineAbs_periodic : Function.Periodic sineAbs 1 := by
  intro x
  simp [sineAbs, mul_add, Real.sin_add_pi]

noncomputable def sineCircle : C(AddCircle (1 : ℝ), ℂ) where
  toFun := sineAbs_periodic.lift
  continuous_toFun := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.mpr
    change Continuous sineAbs
    unfold sineAbs
    fun_prop

@[simp] theorem sineCircle_coe (x : ℝ) : sineCircle (x : AddCircle (1:ℝ)) = sineAbs x := rfl

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem odd_exp_integral (n : ℤ) (e : ℤ) (he : e = 1 ∨ e = -1) :
    (∫ x in (0:ℝ)..1, exp ((e - 2*n : ℂ) * (↑Real.pi : ℂ) * I * x)) =
    -2 / ((e - 2*n : ℂ) * (↑Real.pi : ℂ) * I) := by
  have hz0 : e - 2*n ≠ (0:ℤ) := by rcases he with rfl | rfl <;> omega
  have hz : (e - 2*n : ℂ) ≠ 0 := by exact_mod_cast hz0
  rw [integral_exp_mul_complex (mul_ne_zero (mul_ne_zero hz (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)]
  simp only [ofReal_one, ofReal_zero, mul_one, mul_zero, exp_zero]
  have harg : (e - 2*n : ℂ) * (↑Real.pi : ℂ) * I = (-(n:ℂ))*(2*(↑Real.pi : ℂ)*I) + e*((↑Real.pi : ℂ)*I) := by ring
  have hval : exp (e*((↑Real.pi : ℂ)*I)) = -1 := by
    rcases he with rfl | rfl
    · simp
    · simp [exp_neg]
  calc
    _ = (exp (-(n:ℂ)*(2*(↑Real.pi : ℂ)*I)) * -1 - 1) / ((e - 2*n : ℂ) * (↑Real.pi : ℂ) * I) := by
      rw [harg, exp_add, hval]
    _ = _ := by
      have hn := exp_int_mul_two_pi_mul_I (-n)
      push_cast at hn
      rw [hn]
      congr 1
      ring

theorem sineCircle_coeff (n : ℤ) :
    fourierCoeff sineCircle n = 2 / ((↑Real.pi : ℂ) * (1-4*(n:ℂ)^2)) := by
  rw [fourierCoeff_eq_intervalIntegral sineCircle n 0]
  simp only [zero_add, div_one, one_smul]
  have hr (x : ℝ) (hx : x ∈ Set.uIcc (0:ℝ) 1) :
      fourier (-n) (x : AddCircle (1:ℝ)) • sineCircle (x : AddCircle (1:ℝ)) =
      (exp (((1:ℂ)-2*n)*(↑Real.pi : ℂ)*I*x) - exp (((-1:ℂ)-2*n)*(↑Real.pi : ℂ)*I*x)) * (-I / 2) := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
      (mul_le_of_le_one_right Real.pi_pos.le hx.2)
    simp only [fourier_coe_apply, Int.cast_neg, ofReal_one, div_one, smul_eq_mul,
      sineCircle_coe, sineAbs, abs_of_nonneg hsin, ofReal_sin, ofReal_mul]
    rw [← mul_div_cancel_left₀ (sin ((↑Real.pi : ℂ) * x)) (two_ne_zero : (2:ℂ) ≠ 0), two_sin]
    have he₁ : exp (((1:ℂ)-2*n)*(↑Real.pi : ℂ)*I*x) = exp (2 * (↑Real.pi : ℂ) * I * -(n:ℂ) * x) * exp (((↑Real.pi : ℂ)*x)*I) := by
      rw [← exp_add]
      congr 1
      ring
    have he₂ : exp (((-1:ℂ)-2*n)*(↑Real.pi : ℂ)*I*x) = exp (2 * (↑Real.pi : ℂ) * I * -(n:ℂ) * x) * exp (-((↑Real.pi : ℂ)*x)*I) := by
      rw [← exp_add]
      congr 1
      ring
    rw [he₁, he₂]
    ring
  rw [intervalIntegral.integral_congr hr, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub]
  · have h₁ := odd_exp_integral n 1 (Or.inl rfl)
    have h₂ := odd_exp_integral n (-1) (Or.inr rfl)
    push_cast at h₁ h₂
    rw [h₁, h₂]
    have hp : ((↑Real.pi : ℂ):ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have h₃ : (1:ℂ)-2*n ≠ 0 := by exact_mod_cast (show (1:ℤ)-2*n ≠ 0 by omega)
    have h₄ : (-1:ℂ)-2*n ≠ 0 := by exact_mod_cast (show (-1:ℤ)-2*n ≠ 0 by omega)
    have h₅ : (1:ℂ)-4*(n:ℂ)^2 ≠ 0 := by
      rw [show (1:ℂ)-4*(n:ℂ)^2 = -(((1:ℂ)-2*n)*((-1:ℂ)-2*n)) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero h₃ h₄)
    have hcancel (u : ℂ) :
        (-2) / (u * (↑Real.pi : ℂ) * I) * (-I / 2) = 1 / (u * (↑Real.pi : ℂ)) := by
      rw [div_mul_div_comm]
      rw [show (-2:ℂ)*(-I) = 1*(I*2) by ring,
        show u * (↑Real.pi : ℂ) * I * 2 = (u*(↑Real.pi : ℂ))*(I*2) by ring]
      exact mul_div_mul_right _ _ (mul_ne_zero I_ne_zero two_ne_zero)
    rw [sub_mul, hcancel, hcancel]
    let a : ℂ := 1-2*n
    let b : ℂ := -1-2*n
    have hab : a*b = -(1-4*(n:ℂ)^2) := by dsimp [a,b]; ring
    have hd : b-a = -2 := by dsimp [a,b]; ring
    change (1/(a*(↑Real.pi : ℂ)) - 1/(b*(↑Real.pi : ℂ))) = _
    rw [← div_div, ← div_div, ← sub_div, div_sub_div _ _ h₃ h₄, hab]
    rw [show (1:ℂ)*b-a*1 = -2 by rw [one_mul, mul_one, hd]]
    simp only [div_neg, neg_div, neg_neg, div_div]
    rw [mul_comm]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

#print axioms sineCircle_coeff
end HarmonicSine

namespace HarmonicSine
open Complex

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem sineCircle_coeff_succ (m : ℕ) :
    fourierCoeff sineCircle ((m:ℤ)+1) = (((-(2/Real.pi)) * fourierWeight m : ℝ) : ℂ) := by
  rw [sineCircle_coeff, fourierWeight]
  push_cast
  rw [show (1:ℂ)-4*((m:ℂ)+1)^2 = -(4*((m:ℂ)+1)^2-1) by ring]
  simp only [mul_neg, div_neg, neg_mul, div_mul_div_comm, mul_one]

theorem sineCircle_coeff_neg (n : ℤ) : fourierCoeff sineCircle (-n) = fourierCoeff sineCircle n := by
  simp only [sineCircle_coeff, Int.cast_neg, neg_sq]

theorem sineCircle_coeff_summable : Summable (fourierCoeff sineCircle) := by
  have hpos : Summable (fun m : ℕ => fourierCoeff sineCircle ((m:ℤ)+1)) := by
    simp_rw [sineCircle_coeff_succ]
    exact Complex.summable_ofReal.mpr (summable_fourierWeight.mul_left _)
  exact Summable.of_add_one_of_neg_add_one hpos (by simpa only [sineCircle_coeff_neg] using hpos)

theorem fourier_real_projection (n : ℤ) (x : ℝ) :
    (fourier n (x : AddCircle (1:ℝ))).re = Real.cos (2 * Real.pi * (n:ℝ) * x) := by
  rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  have h : (2 : ℂ) * (↑Real.pi : ℂ) * I * n * x =
      ((2 * Real.pi * (n:ℝ) * x : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

theorem summable_fourier_cosine (x : ℝ) :
    Summable (fun m : ℕ => fourierWeight m * Real.cos (2 * Real.pi * ((m+1:ℕ):ℝ) * x)) := by
  refine summable_fourierWeight.of_norm_bounded _ (fun m => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (fourierWeight_pos m), Real.norm_eq_abs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.2
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (fourierWeight_pos m).le

theorem abs_sine_fourier (x : ℝ) :
    |Real.sin (Real.pi*x)| - 2 / Real.pi =
    -(4/Real.pi) * ∑' m : ℕ, fourierWeight m * Real.cos (2*Real.pi*((m+1:ℕ):ℝ)*x) := by
  let g (n : ℤ) := (fourierCoeff sineCircle n • fourier n (x : AddCircle (1:ℝ))).re
  have hg : HasSum g |Real.sin (Real.pi*x)| := by
    have h := reCLM.hasSum (has_pointwise_sum_fourier_series_of_summable
      sineCircle_coeff_summable (x : AddCircle (1:ℝ)))
    simpa only [reCLM_apply, sineCircle_coe, sineAbs, ofReal_re] using h
  have hzero : g 0 = 2/Real.pi := by
    simp [g, sineCircle_coeff, ← ofReal_div]
  have hplus (m : ℕ) : g ((m:ℤ)+1) =
      -(2/Real.pi) * (fourierWeight m * Real.cos (2*Real.pi*((m+1:ℕ):ℝ)*x)) := by
    simp only [g, sineCircle_coeff_succ, smul_eq_mul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, fourier_real_projection, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Nat.cast_add, Nat.cast_one, mul_assoc]
  have hminus (m : ℕ) : g (-((m:ℤ)+1)) = g ((m:ℤ)+1) := by
    simp only [g, sineCircle_coeff_neg, sineCircle_coeff_succ, smul_eq_mul, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero, fourier_real_projection, Int.cast_neg,
      mul_neg, neg_mul, Real.cos_neg]
  have hps : Summable (fun m : ℕ => g ((m:ℤ)+1)) := by
    simp_rw [hplus]
    exact (summable_fourier_cosine x).mul_left _
  have hms : Summable (fun m : ℕ => g (-((m:ℤ)+1))) := by
    simpa only [hminus] using hps
  have h := hg.tsum_eq
  rw [tsum_of_add_one_of_neg_add_one hps hms, hzero] at h
  simp_rw [hminus, hplus, tsum_mul_left] at h
  rw [← h]
  ring

theorem centered_eq_cosine_tsum (x : ℝ) (N : ℕ) :
    centered x N = -(4/Real.pi) *
      ∑' m, fourierWeight m * cosinePartial (((m+1:ℕ):ℝ)*x) N := by
  let y (k : ℕ) : ℝ := ((k+1:ℕ):ℝ)*x
  have ht (k m : ℕ) :
      fourierWeight m *
        (Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * x)) /
          ((k + 1 : ℕ) : ℝ)) =
        (fourierWeight m * Real.cos (2 * Real.pi * ((m+1:ℕ):ℝ) * y k)) /
          ((k+1:ℕ):ℝ) := by
    rw [mul_div_assoc]
    congr 3
    dsimp [y]
    ring
  symm
  unfold cosinePartial
  simp_rw [Finset.mul_sum, ht]
  rw [Summable.tsum_finsetSum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro k _
    have hs :
        (∑' m : ℕ, (fourierWeight m * Real.cos (2 * Real.pi * ((m+1:ℕ):ℝ) * y k)) /
          ((k+1:ℕ):ℝ)) =
        (∑' m : ℕ, fourierWeight m * Real.cos (2 * Real.pi * ((m+1:ℕ):ℝ) * y k)) *
          (((k+1:ℕ):ℝ)⁻¹) := by simp only [div_eq_mul_inv, tsum_mul_right]
    rw [hs, ← mul_assoc, ← abs_sine_fourier, ← div_eq_mul_inv]
    dsimp [y]
    rw [mul_assoc]
  · intro k hk
    simpa only [div_eq_mul_inv] using
      ((summable_fourier_cosine (y k)).mul_right (((k+1:ℕ):ℝ)⁻¹))

#print axioms abs_sine_fourier
#print axioms centered_eq_cosine_tsum
end HarmonicSine


open GenContFract
open GenContFract (of)
namespace HarmonicSine

theorem contsAux_int (x : ℝ) (n : ℕ) :
    ∃ c : Pair ℤ, (of x).contsAux n = c.map (↑) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with (_ | _ | n)
    · exact ⟨⟨1,0⟩, by simp [contsAux, Pair.map]⟩
    · exact ⟨⟨⌊x⌋,1⟩, by simp [contsAux, Pair.map]⟩
    · obtain ⟨b, hb⟩ := ih (n+1) (by omega)
      cases hs : (of x).s.get? n with
      | none =>
        exact ⟨b, (contsAux_stable_of_terminated (Nat.le_succ _) hs).trans hb⟩
      | some gp =>
        obtain ⟨a, ha⟩ := ih n (by omega)
        obtain ⟨hgp, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
        refine ⟨⟨z*b.a+a.a,z*b.b+a.b⟩, ?_⟩
        rw [contsAux_recurrence hs ha hb, hgp, hz]
        cases a
        cases b
        simp [nextConts, nextNum, nextDen, Pair.map]

theorem conts_int (x : ℝ) (n : ℕ) :
    ∃ p q : ℤ, (of x).nums n = p ∧ (of x).dens n = q := by
  obtain ⟨⟨p,q⟩, h⟩ := contsAux_int x (n+1)
  exact ⟨p, q, by simp [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, h, Pair.map],
    by simp [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h, Pair.map]⟩

theorem of_not_terminated (x : ℝ) (hx : Irrational x) (n : ℕ) : ¬ (of x).TerminatedAt n := by
  intro h
  obtain ⟨r, hr⟩ := (terminates_iff_rat x).mp ⟨n,h⟩
  exact hx ⟨r, hr.symm⟩

theorem of_den_one_le (x : ℝ) (hx : Irrational x) (n : ℕ) : 1 ≤ (of x).dens n := by
  have hf : (1:ℝ) ≤ ((n+1).fib : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  exact hf.trans (succ_nth_fib_le_of_nth_den (Or.inr (of_not_terminated x hx (n-1))))

theorem real_abs_neg_one_natPow (n : ℕ) : |(-1:ℝ)^n| = 1 := by
  rw [← pow_abs]
  simp

theorem abs_consecutive_determinant (x : ℝ) (hx : Irrational x) (n : ℕ) :
    |(of x).nums n * (of x).dens (n+1) - (of x).dens n * (of x).nums (n+1)| = 1 := by
  have h := (SimpContFract.of x).determinant (of_not_terminated x hx n)
  change (of x).nums n * (of x).dens (n+1) - (of x).dens n * (of x).nums (n+1) = _ at h
  rw [h, real_abs_neg_one_natPow]

theorem conts_eq_reduced_convergent (x : ℝ) (hx : Irrational x) (n : ℕ) :
    (of x).nums n = ((x.convergent n).num : ℝ) ∧ (of x).dens n = ((x.convergent n).den : ℝ) := by
  obtain ⟨p,q,hp,hq⟩ := conts_int x n
  obtain ⟨p',q',hp',hq'⟩ := conts_int x (n+1)
  have hq0 : (0:ℤ) < q := by
    have h := of_den_one_le x hx n
    rw [hq] at h
    exact_mod_cast (show (0:ℝ) < (q:ℝ) by linarith)
  let r := x.convergent n
  have hr : r = Rat.divInt p q := by
    apply Rat.cast_injective (α := ℝ)
    rw [← Real.convs_eq_convergent, conv_eq_num_div_den, hp, hq,
      Rat.cast_divInt_of_ne_zero _ (Int.cast_ne_zero.mpr hq0.ne')]
  obtain ⟨c,hpc,hqc⟩ := Rat.num_den_mk hq0.ne' hr
  have hc : 0 < c := by
    have h := hq0
    rw [hqc] at h
    exact pos_of_mul_pos_left h (by positivity)
  have hdet := abs_consecutive_determinant x hx n
  rw [hp,hq,hp',hq'] at hdet
  have hi : |p*q'-q*p'| = (1:ℤ) := by exact_mod_cast hdet
  rw [hpc,hqc,show c*r.num*q'-c*(r.den:ℤ)*p' =
    c*(r.num*q'-(r.den:ℤ)*p') by ring,abs_mul,abs_of_pos hc] at hi
  have hc1 : c = 1 := Int.eq_one_of_mul_eq_one_right hc.le hi
  simp [hp,hq,hpc,hqc,hc1,r]

#print axioms conts_eq_reduced_convergent

theorem cf_den_growth (x : ℝ) (hx : Irrational x) (j : ℕ) :
    (of x).dens j + (of x).dens (j+1) ≤ (of x).dens (j+2) := by
  obtain ⟨gp, hg⟩ := Option.ne_none_iff_exists'.1 (of_not_terminated x hx (j+1))
  have ha := (of_partNum_eq_one_and_exists_int_partDen_eq hg).1
  have hb := of_one_le_get?_partDen (partDen_eq_s_b hg)
  rw [dens_recurrence hg rfl rfl, ha, one_mul]
  have h := mul_le_mul_of_nonneg_right hb (zero_le_one.trans (of_den_one_le x hx (j+1)))
  linarith

noncomputable def cfError (x : ℝ) (j : ℕ) : ℝ :=
  |(of x).dens j * x - (of x).nums j|

theorem cf_error_upper (x : ℝ) (hx : Irrational x) (j : ℕ) :
    cfError x j ≤ 1 / (of x).dens (j+1) := by
  have hq : 0 < (of x).dens j := zero_lt_one.trans_le (of_den_one_le x hx j)
  have eq : cfError x j = (of x).dens j * |x-(of x).convs j| := by
    unfold cfError
    rw [conv_eq_num_div_den]
    calc
      _ = |(of x).dens j * (x - (of x).nums j / (of x).dens j)| := by
        congr 1
        field_simp [hq.ne']; ring
      _ = _ := by rw [abs_mul, abs_of_pos hq]
  rw [eq]
  calc
    _ ≤ (of x).dens j * (1 / ((of x).dens j * (of x).dens (j+1))) :=
      mul_le_mul_of_nonneg_left (abs_sub_convs_le (of_not_terminated x hx j)) hq.le
    _ = _ := by
      have hq' : 0 < (of x).dens (j+1) := zero_lt_one.trans_le (of_den_one_le x hx (j+1))
      field_simp [hq.ne', hq'.ne']

theorem cf_error_lower (x : ℝ) (hx : Irrational x) (j : ℕ) :
    1 / (2 * (of x).dens (j+1)) ≤ cfError x j := by
  let q (j : ℕ) := (of x).dens j
  let p (j : ℕ) := (of x).nums j
  have hq (j : ℕ) : 0 < q j := zero_lt_one.trans_le (of_den_one_le x hx j)
  have heq : p j * q (j+1) - q j * p (j+1) =
      q j * (q (j+1)*x-p (j+1)) - q (j+1) * (q j*x-p j) := by ring
  have hdet := abs_consecutive_determinant x hx j
  change |p j*q (j+1)-q j*p (j+1)| = 1 at hdet
  rw [heq] at hdet
  have ht := abs_sub_le (q j*(q (j+1)*x-p (j+1))) 0 (q (j+1)*(q j*x-p j))
  rw [sub_zero, zero_sub, abs_neg] at ht
  rw [hdet, abs_mul, abs_mul, abs_of_pos (hq j), abs_of_pos (hq (j+1))] at ht
  change 1 ≤ q j*cfError x (j+1)+q (j+1)*cfError x j at ht
  have hb := mul_le_mul_of_nonneg_left (cf_error_upper x hx (j+1)) (hq j).le
  change q j*cfError x (j+1) ≤ q j*(1/q (j+2)) at hb
  have hc : q j*(1/q (j+2)) ≤ 1/2 := by
    rw [mul_one_div, div_le_iff₀ (hq (j+2))]
    have hd : q j + q (j+1) ≤ q (j+2) := cf_den_growth x hx j
    have hm : q j ≤ q (j+1) := of_den_mono
    linarith
  change 1/(2*q (j+1)) ≤ cfError x j
  apply (div_le_iff₀ (mul_pos (by norm_num) (hq (j+1)))).2
  linarith [hb.trans hc]

#print axioms cf_den_growth
#print axioms cf_error_upper
#print axioms cf_error_lower
end HarmonicSine

namespace HarmonicSine

noncomputable def distNearest (y : ℝ) := |y-(round y : ℝ)|

theorem distNearest_pos {y : ℝ} (hy : Irrational y) : 0 < distNearest y :=
  abs_pos.mpr (sub_ne_zero.mpr (hy.ne_int _))

theorem sine_abs_distNearest (y : ℝ) :
    |Real.sin (Real.pi*y)| = Real.sin (Real.pi * distNearest y) := by
  let t := y - (round y : ℝ)
  have ht : |t| ≤ 1/2 := abs_sub_round y
  have hpos : 0 ≤ Real.sin (Real.pi * |t|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_right Real.pi_pos.le (by linarith))
  have he : Real.pi*y = Real.pi*t+(round y:ℝ)*Real.pi := by dsimp [t]; ring
  have hsign : |(-1:ℝ)^(round y)| = 1 := by
    rw [← Real.norm_eq_abs, norm_zpow, norm_neg, norm_one, one_zpow]
  rw [he, Real.sin_add_int_mul_pi, abs_mul, hsign, one_mul]
  change |Real.sin (Real.pi*t)| = Real.sin (Real.pi*|t|)
  by_cases h : 0 ≤ t
  · rw [abs_of_nonneg h] at hpos ⊢
    exact abs_of_nonneg hpos
  · have hn : t ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos hn, mul_neg, Real.sin_neg] at hpos ⊢
    exact abs_of_nonpos (neg_nonneg.mp hpos)

theorem sine_nonzero_of_irrational {y : ℝ} (hy : Irrational y) :
    Real.sin (Real.pi*y) ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp h
  apply hy.ne_int z
  exact mul_left_cancel₀ Real.pi_ne_zero (hz.symm.trans (mul_comm (z:ℝ) Real.pi))

theorem reciprocal_square_summable :
    Summable (fun m : ℕ => 1 / (((m+1:ℕ):ℝ)^2)) :=
  (summable_nat_add_iff (f := fun m : ℕ => 1 / ((m:ℝ)^2)) 1).2
    (Real.summable_one_div_nat_pow.2 (by norm_num))

theorem cf_den_strict (x : ℝ) (hx : Irrational x) :
    StrictMono (fun j : ℕ => (x.convergent (j+1)).den) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := cf_den_growth x hx j
  have hp := of_den_one_le x hx j
  have hl : (of x).dens (j+1) < (of x).dens (j+1+1) := by linarith
  rw [(conts_eq_reduced_convergent x hx _).2, (conts_eq_reduced_convergent x hx _).2] at hl
  exact_mod_cast hl

theorem cf_reciprocal_square_summable (x : ℝ) (hx : Irrational x) :
    Summable (fun j : ℕ => 1 / ((of x).dens j)^2) := by
  apply (summable_nat_add_iff (f := fun j : ℕ => 1 / ((of x).dens j)^2) 1).1
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  simpa only [(conts_eq_reduced_convergent x hx _).2] using
    h.comp_injective (cf_den_strict x hx).injective

noncomputable def divisorSeries (x : ℝ) (m : ℕ) :=
  Real.log (1 / distNearest (((m+1:ℕ):ℝ)*x)) / (((m+1:ℕ):ℝ)^2)

theorem divisorSeries_nonneg (x : ℝ) (hx : Irrational x) (m : ℕ) : 0 ≤ divisorSeries x m := by
  have hd := distNearest_pos (hx.natCast_mul (Nat.succ_ne_zero m))
  have hh := abs_sub_round (((m+1:ℕ):ℝ)*x)
  change distNearest _ ≤ _ at hh
  apply div_nonneg _ (by positivity)
  apply Real.log_nonneg
  exact (le_div_iff₀ hd).2 (by linarith)

theorem summable_divisorSeries_iff_cf (x : ℝ) (hx : Irrational x) :
    Summable (divisorSeries x) ↔ Summable (denominatorTest x) := by
  classical
  let q (j : ℕ) := (of x).dens j
  have hq (j : ℕ) : 0 < q j := zero_lt_one.trans_le (of_den_one_le x hx j)
  have hcf₀ (j : ℕ) : 0 ≤ denominatorTest x j :=
    div_nonneg (Real.log_nonneg (of_den_one_le x hx (j+1))) (by positivity)
  constructor
  · intro hs
    apply (summable_nat_add_iff (f := denominatorTest x) 1).1
    let e (j : ℕ) := (x.convergent (j+1)).den - 1
    have hm (j : ℕ) : e j + 1 = (x.convergent (j+1)).den :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Rat.den_nz _))
    have he : Function.Injective e := by
      intro a b hab
      apply (cf_den_strict x hx).injective
      change (x.convergent (a+1)).den = (x.convergent (b+1)).den
      rw [← hm a, ← hm b, hab]
    apply summable_subsequence_test hs he (fun j => hcf₀ (j+1))
    intro j
    have hden : (((e j+1:ℕ):ℝ)) = q (j+1) := by
      rw [hm]
      exact (conts_eq_reduced_convergent x hx _).2.symm
    have hd := distNearest_pos (hx.natCast_mul (Nat.succ_ne_zero (e j)))
    have hd' : distNearest (q (j+1)*x) ≤ 1/q (j+1+1) := by
      have hh := round_le (q (j+1)*x) (x.convergent (j+1)).num
      rw [← (conts_eq_reduced_convergent x hx _).1] at hh
      exact hh.trans (cf_error_upper x hx (j+1))
    rw [hden] at hd
    have ht : q (j+1+1) ≤ 1 / distNearest (q (j+1)*x) := by
      exact (le_div_iff₀ hd).2 (by linarith [(le_div_iff₀ (hq _)).1 hd'])
    unfold divisorSeries denominatorTest
    rw [hden]
    exact div_le_div_of_nonneg_right (Real.log_le_log (hq _) ht) (by positivity)
  · intro hcf
    let f (j : ℕ) := Real.log (2 * q (j+1)) / (q j)^2
    have hf : Summable f := by
      have ht := hcf.add ((cf_reciprocal_square_summable x hx).mul_left (Real.log 2))
      apply ht.congr
      intro j
      simp only [f, Real.log_mul (show (2:ℝ) ≠ 0 by norm_num) (hq _).ne', add_div,
        denominatorTest, q]
      ring
    have hf₀ (j : ℕ) : 0 ≤ f j :=
      div_nonneg (Real.log_nonneg (by dsimp [q]; linarith [of_den_one_le x hx (j+1)]))
        (by positivity)
    let reg (m : ℕ) := 1 / (2 * ((m+1:ℕ):ℝ)) ≤ distNearest (((m+1:ℕ):ℝ)*x)
    have fact (m : {i : ℕ // ¬ reg i}) :
        ∃ p : ℕ × ℕ, (m.val+1) = (p.2+1) * (x.convergent p.1).den ∧
          distNearest (((m.val+1:ℕ):ℝ)*x) = (((p.2+1:ℕ):ℝ)) * cfError x p.1 := by
      obtain ⟨j,k,hk,hm,hd⟩ := round_small_divisor_factor x (m.val+1)
        (Nat.succ_pos _) (lt_of_not_ge m.property)
      have hk' : k-1+1 = k := Nat.sub_add_cancel hk
      refine ⟨(j,k-1), ?_, ?_⟩
      · simpa only [hk'] using hm
      · simpa only [distNearest, cfError, hk', (conts_eq_reduced_convergent x hx j).1,
          (conts_eq_reduced_convergent x hx j).2] using hd
    choose e he using fact
    have hinj : Function.Injective e := by
      intro a b hab
      apply Subtype.ext
      have h := (he a).1.trans (hab ▸ (he b).1.symm)
      omega
    refine summable_cutoff_product (divisorSeries_nonneg x hx) summable_log_regular_majorant
      (fun m => div_nonneg (Real.log_nonneg (by
        have h : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith)) (by positivity))
      ?_ hf reciprocal_square_summable hf₀ (fun _ => by positivity) e hinj ?_
    · intro m hm
      have ht : 1/distNearest (((m+1:ℕ):ℝ)*x) ≤ 2*((m+1:ℕ):ℝ) := by
        have hd := distNearest_pos (hx.natCast_mul (Nat.succ_ne_zero m))
        exact (div_le_iff₀ hd).2 (by linarith [(div_le_iff₀ (show (0:ℝ) < 2*((m+1:ℕ):ℝ) by positivity)).1 hm])
      unfold divisorSeries
      exact div_le_div_of_nonneg_right (Real.log_le_log (by
        exact one_div_pos.mpr (distNearest_pos (hx.natCast_mul (Nat.succ_ne_zero m)))) ht) (by positivity)
    · intro m
      let k : ℝ := (((e m).2+1:ℕ):ℝ)
      let j : ℕ := (e m).1
      have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast Nat.succ_pos _
      have hpos : 0 < k := by linarith
      have hden : (((m.val+1:ℕ):ℝ)) = k*q j := by
        rw [(he m).1, Nat.cast_mul]
        change k * ((x.convergent j).den:ℝ) = k*q j
        rw [← (conts_eq_reduced_convergent x hx j).2]
      have hd : distNearest (((m.val+1:ℕ):ℝ)*x) = k * cfError x j := (he m).2
      have hb := cf_error_lower x hx j
      have ht : 1/(k * cfError x j) ≤ 2*q (j+1) := by
        have hE := (one_div_pos.mpr (mul_pos (by norm_num) (hq (j+1)))).trans_le hb
        have he' : 1 ≤ 2*q (j+1)*cfError x j := by
          linarith [(div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) (hq (j+1)))).1 hb]
        apply (div_le_iff₀ (mul_pos hpos hE)).2
        nlinarith [mul_le_mul_of_nonneg_right hk (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hq (j+1)).le) hE.le)]
      unfold divisorSeries
      rw [hd, hden]
      change Real.log (1/(k*cfError x j)) / (k*q j)^2 ≤ f j * (1/k^2)
      calc
        _ ≤ Real.log (2*q (j+1)) / (k*q j)^2 :=
          div_le_div_of_nonneg_right (Real.log_le_log (one_div_pos.mpr (mul_pos hpos
            ((one_div_pos.mpr (mul_pos (by norm_num) (hq (j+1)))).trans_le hb))) ht)
            (by positivity)
        _ = _ := by simp only [f, mul_pow, div_mul_div_comm, mul_one, mul_comm (k^2)]

#print axioms summable_divisorSeries_iff_cf
end HarmonicSine

namespace HarmonicSine

theorem summable_log_distance_iff (x A : ℝ) (hx : Irrational x) :
    Summable (fun m : ℕ => fourierWeight m *
      (-Real.log (2 * |Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)|) + A))
      ↔ Summable (divisorSeries x) := by
  let y (m : ℕ) := (((m+1:ℕ):ℝ)*x)
  let l (m : ℕ) := Real.log (1/distNearest (y m))
  let s (m : ℕ) := -Real.log (2 * |Real.sin (Real.pi * y m)|) + A
  have hl (m : ℕ) : 0 ≤ l m := by
    have hd := distNearest_pos (hx.natCast_mul (Nat.succ_ne_zero m))
    have hh := abs_sub_round (y m)
    change distNearest (y m) ≤ 1/2 at hh
    exact Real.log_nonneg ((le_div_iff₀ hd).2 (by linarith))
  have herr : Summable (fun m : ℕ => fourierWeight m * (s m-l m)) := by
    refine (summable_fourierWeight.mul_right (|A|+Real.log (2*Real.pi))).of_norm_bounded _ (fun m => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (fourierWeight_pos m), Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (fourierWeight_pos m).le
    have hb := log_sine_distance_bound (distNearest (y m))
      (distNearest_pos (hx.natCast_mul (Nat.succ_ne_zero m))) (abs_sub_round (y m))
    rw [← sine_abs_distNearest] at hb
    have hnon : 0 ≤ Real.log (2 * |Real.sin (Real.pi * y m)|) + l m :=
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)).trans hb.1
    calc
      _ = |A - (Real.log (2 * |Real.sin (Real.pi * y m)|) + l m)| := by
        dsimp [s]
        congr 1
        ring
      _ ≤ |A| + |Real.log (2 * |Real.sin (Real.pi * y m)|) + l m| := by
        have h := abs_sub_le A 0 (Real.log (2 * |Real.sin (Real.pi * y m)|) + l m)
        simpa only [sub_zero, zero_sub, abs_neg] using h
      _ ≤ _ := by rw [abs_of_nonneg hnon]; exact add_le_add_left hb.2 _
  have hws : Summable (fun m : ℕ => fourierWeight m * s m) ↔
      Summable (fun m : ℕ => fourierWeight m * l m) := by
    constructor
    · intro h
      convert h.sub herr using 1
      funext m
      ring
    · intro h
      convert h.add herr using 1
      funext m
      ring
  have heq (m : ℕ) : s m = -Real.log (2 * |Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)|) + A := by
    simp [s,y, mul_assoc]
  simp_rw [← heq]
  rw [hws]
  have h₁ (m : ℕ) : fourierWeight m ≤ 1 / (((m+1:ℕ):ℝ)^2) := by
    unfold fourierWeight
    have hm : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h₂ (m : ℕ) : 1 / (((m+1:ℕ):ℝ)^2) ≤ 4 * fourierWeight m := by
    unfold fourierWeight
    let q : ℝ := ((m+1:ℕ):ℝ)
    have hp : 0 < q := by dsimp [q]; positivity
    have hb : 0 < 4*q^2-1 := by
      have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast Nat.succ_pos m
      nlinarith
    change 1/q^2 ≤ 4*(1/(4*q^2-1))
    rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hp) hb]
    linarith
  constructor
  · intro h
    refine (h.mul_left 4).of_nonneg_of_le (divisorSeries_nonneg x hx) (fun m => ?_)
    change l m / (((m+1:ℕ):ℝ)^2) ≤ 4 * (fourierWeight m*l m)
    rw [← one_div_mul_eq_div, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h₂ m) (hl m)
  · intro h
    refine h.of_nonneg_of_le (fun m => mul_nonneg (fourierWeight_pos m).le (hl m)) (fun m => ?_)
    change fourierWeight m * l m ≤ l m / (((m+1:ℕ):ℝ)^2)
    rw [← one_div_mul_eq_div]
    exact mul_le_mul_of_nonneg_right (h₁ m) (hl m)

/-- Exact convergence criterion, limiting value, and divergence of the centered sums. -/
theorem full_convergence : FullConvergenceClaim := by
  intro x hx
  let A : ℝ := 2 + Real.log 2
  have hs (m : ℕ) : Real.sin (Real.pi * (((m+1:ℕ):ℝ)*x)) ≠ 0 :=
    sine_nonzero_of_irrational (hx.natCast_mul (Nat.succ_ne_zero m))
  apply exact_limit_of_analytic_inputs x A A
  · exact centered_eq_cosine_tsum x
  · intro N m
    exact cosinePartial_uniform_lower _ _
  · intro N m
    simpa only [mul_assoc] using cosinePartial_uniform_upper _ N (hs m)
  · intro m
    simpa only [mul_assoc] using cosinePartial_tendsto_log _ (hs m)
  · exact (summable_log_distance_iff x A hx).trans (summable_divisorSeries_iff_cf x hx)

#print axioms full_convergence
end HarmonicSine

namespace HarmonicSine

theorem cosinePartial_integer (z : ℤ) (N : ℕ) :
    cosinePartial (z:ℝ) N = ∑ k ∈ Finset.range N, 1 / ((k+1:ℕ):ℝ) := by
  unfold cosinePartial
  apply Finset.sum_congr rfl
  intro k _
  have heq : 2 * Real.pi * ((k+1:ℕ):ℝ) * (z:ℝ) =
      2 * ((((k+1:ℕ):ℤ)*z : ℤ):ℝ) * Real.pi := by push_cast; ring
  rw [heq]
  have hcos : Real.cos (2 * ((((k+1:ℕ):ℤ)*z : ℤ):ℝ) * Real.pi) = 1 := by
    rw [show 2 * ((((k+1:ℕ):ℤ)*z : ℤ):ℝ) * Real.pi =
      ((((k+1:ℕ):ℤ)*z : ℤ):ℝ) * (2*Real.pi) by ring]
    exact Real.cos_int_mul_two_pi _
  rw [hcos]

/-- Rational angles have a resonant Fourier row, forcing divergence to minus infinity. -/
theorem centered_rat_atBot (r : ℚ) : Tendsto (centered (r:ℝ)) atTop atBot := by
  let m := r.den-1
  let A : ℝ := 2+Real.log 2
  have hm : m+1 = r.den := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Rat.den_nz r))
  have he : (((m+1:ℕ):ℝ)*(r:ℝ)) = (r.num:ℝ) := by
    rw [hm, Rat.cast_def]
    have hd : (r.den:ℝ) ≠ 0 := by exact_mod_cast Rat.den_nz r
    field_simp [hd]
  have hs : ¬ Summable (fun k : ℕ => 1 / ((k+1:ℕ):ℝ)) := by
    intro h
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun k : ℕ => 1 / (k:ℝ)) 1).1 h)
  have ht : Tendsto (cosinePartial (((m+1:ℕ):ℝ)*(r:ℝ))) atTop atTop := by
    rw [he]
    have hc : cosinePartial (r.num:ℝ) = _ := funext (cosinePartial_integer r.num)
    rw [hc]
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (f := fun k : ℕ => 1/((k+1:ℕ):ℝ)) (fun _ => by positivity)).1 hs
  let f (N k : ℕ) := fourierWeight k * (cosinePartial (((k+1:ℕ):ℝ)*(r:ℝ)) N + A)
  have hnon (N k : ℕ) : 0 ≤ f N k := by
    apply mul_nonneg (fourierWeight_pos k).le
    have h := cosinePartial_uniform_lower (((k+1:ℕ):ℝ)*(r:ℝ)) N
    dsimp [A]
    linarith
  have hf (N : ℕ) : Summable (f N) := by
    simpa only [f, mul_add] using
      (summable_weighted_cosinePartial (r:ℝ) N).add (summable_fourierWeight.mul_right A)
  have hm0 : Tendsto (fun N => f N m) atTop atTop := by
    apply (tendsto_const_mul_atTop_of_pos (fourierWeight_pos m)).2
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht.eventually_ge_atTop (b-A)] with N hN
    linarith
  have hsum : Tendsto (fun N => ∑' k, f N k) atTop atTop :=
    tendsto_atTop_mono (fun N => (hf N).le_tsum m (fun k _ => hnon N k)) hm0
  let c := ∑' k, fourierWeight k * A
  have heq (N : ℕ) : centered (r:ℝ) N = -(4/Real.pi) * ((∑' k, f N k) - c) := by
    rw [centered_eq_cosine_tsum]
    dsimp [f,c]
    simp_rw [mul_add]
    rw [(summable_weighted_cosinePartial (r:ℝ) N).tsum_add (summable_fourierWeight.mul_right A),
      add_sub_cancel_right]
  rw [funext heq]
  have hshift : Tendsto (fun N => (∑' k, f N k) - c) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hsum.eventually_ge_atTop (b+c)] with N hN
    linarith
  exact (tendsto_const_mul_atBot_of_neg (by
    have h : 0 < 4/Real.pi := div_pos (by norm_num) Real.pi_pos
    linarith)).2 hshift

theorem logarithmicLimit_absolute (x : ℝ) (hx : Irrational x)
    (h : Summable (denominatorTest x)) :
    Summable (fun m : ℕ =>
      ‖Real.log (2 * |Real.sin (Real.pi * (((m+1:ℕ):ℝ)*x))|) / (4*(((m+1:ℕ):ℝ)^2)-1)‖) := by
  have h' := (summable_log_distance_iff x 0 hx).2 ((summable_divisorSeries_iff_cf x hx).2 h)
  apply Summable.norm
  apply h'.neg.congr
  intro m
  unfold fourierWeight
  ring

#print axioms centered_rat_atBot
#print axioms logarithmicLimit_absolute
end HarmonicSine
