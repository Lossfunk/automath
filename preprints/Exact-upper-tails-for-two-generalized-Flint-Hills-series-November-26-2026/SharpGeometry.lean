import SigmaRateUniform

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

/-- Denominator-dependent Farey isolation radius. -/
noncomputable def fareyRadius (N : ℕ) (q : ℝ) : ℝ := 1/(4*q*(N:ℝ))

theorem fareyRadius_pos {N : ℕ} (hN : 0<N) {q : ℝ} (hq : 0<q) :
    0<fareyRadius N q := by
  unfold fareyRadius
  positivity

theorem variable_pole_disjoint {N : ℕ} {r s : ℚ}
    (hr : r∈prefixRationalPoles N) (hs : s∈prefixRationalPoles N) (hne : r≠s) :
    Disjoint (poleInterval (r:ℝ) (fareyRadius N r.den))
      (poleInterval (s:ℝ) (fareyRadius N s.den)) := by
  have hrD : (r.den:ℝ)≤N := by exact_mod_cast ((prefixRationalPoles_mem N r).1 hr).2
  have hsD : (s.den:ℝ)≤N := by exact_mod_cast ((prefixRationalPoles_mem N s).1 hs).2
  have hr0 : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hs0 : (0:ℝ)<s.den := by exact_mod_cast s.den_pos
  have hN : (0:ℝ)<N := hr0.trans_le hrD
  have hr' : fareyRadius N r.den ≤ 1/(4*(r.den:ℝ)*(s.den:ℝ)) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hsD (by positivity))
  have hs' : fareyRadius N s.den ≤ 1/(4*(r.den:ℝ)*(s.den:ℝ)) := by
    unfold fareyRadius
    apply one_div_le_one_div_of_le (by positivity)
    calc
      4*(r.den:ℝ)*(s.den:ℝ) = 4*(s.den:ℝ)*(r.den:ℝ) := by ring
      _ ≤ 4*(s.den:ℝ)*(N:ℝ) := mul_le_mul_of_nonneg_left hrD (by positivity)
  have hsep := rational_pole_separation hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' : |x-(r:ℝ)| < fareyRadius N r.den := abs_lt.mpr
    ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩
  have hy' : |x-(s:ℝ)| < fareyRadius N s.den := abs_lt.mpr
    ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
  have htri : |(r:ℝ)-(s:ℝ)| ≤ |x-(r:ℝ)|+|x-(s:ℝ)| := by
    have h := abs_sub_le (r:ℝ) x (s:ℝ)
    rwa [abs_sub_comm (r:ℝ) x] at h
  have hle := hsep.trans htri
  rw [show (1:ℝ)/(4*(r.den:ℝ)*(s.den:ℝ)) = (1/((r.den:ℝ)*(s.den:ℝ)))/4 by ring] at hr' hs'
  linarith [show 0≤(1:ℝ)/((r.den:ℝ)*(s.den:ℝ)) by positivity]

theorem variable_radius_endpoint_ok {N : ℕ} {r : ℚ} (hr : r∈prefixRationalPoles N) :
    fareyRadius N r.den ≤ 1 ∧
      ((r:ℝ)=0 ∨ fareyRadius N r.den≤(r:ℝ)) ∧
      ((r:ℝ)=1 ∨ fareyRadius N r.den≤1-(r:ℝ)) := by
  have hr0 : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hr1 : (1:ℝ)≤r.den := by exact_mod_cast r.den_pos
  have hN : (1:ℝ)≤N := hr1.trans (by exact_mod_cast ((prefixRationalPoles_mem N r).1 hr).2)
  have hr' : fareyRadius N r.den ≤ 1/(r.den:ℝ) := by
    unfold fareyRadius
    apply one_div_le_one_div_of_le hr0
    nlinarith [mul_nonneg hr0.le (sub_nonneg.mpr hN)]
  have h := rational_pole_endpoint_separation r ((prefixRationalPoles_mem N r).1 hr).1
  exact ⟨hr'.trans ((div_le_one hr0).2 hr1),
    h.1.imp (fun hr => by simp [hr]) (fun hr => hr'.trans hr),
    h.2.imp (fun hr => by simp [hr]) (fun hr => hr'.trans hr)⟩

theorem variable_union_volume (N : ℕ) (w : ℚ → ℝ)
    (hW : ∀ r∈prefixRationalPoles N, 0≤w r ∧ w r≤fareyRadius N r.den) :
    (volume (⋃ r ∈ prefixRationalPoles N, poleInterval (r:ℝ) (w r))).toReal =
      ∑ r ∈ prefixRationalPoles N, poleSides (r:ℝ)*w r := by
  rw [measure_biUnion_finset]
  · have hh (r : ℚ) (hr : r∈prefixRationalPoles N) :
      volume (poleInterval (r:ℝ) (w r)) = ENNReal.ofReal (poleSides (r:ℝ)*w r) := by
      have h := variable_radius_endpoint_ok hr
      have hu : (r:ℝ)∈Icc (0:ℝ) 1 := by
        obtain ⟨h₁,h₂⟩ := ((prefixRationalPoles_mem N r).1 hr).1
        exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
      exact pole_ball_volume hu h.1 h.2.1 h.2.2 (hW r hr).1 (hW r hr).2
    rw [ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl (fun r hr => by
        rw [hh r hr,ENNReal.toReal_ofReal (mul_nonneg (poleSides_nonneg _) (hW r hr).1)])
    · intro r hr
      rw [hh r hr]
      exact ENNReal.ofReal_ne_top
  · intro r hr s hs hne
    exact (variable_pole_disjoint hr hs hne).mono
      (poleInterval_mono _ (hW _ hr).2) (poleInterval_mono _ (hW _ hs).2)
  · intro r hr
    exact measurableSet_Icc.inter measurableSet_Ioo

#print axioms variable_pole_disjoint
#print axioms variable_union_volume
end FlintHills
