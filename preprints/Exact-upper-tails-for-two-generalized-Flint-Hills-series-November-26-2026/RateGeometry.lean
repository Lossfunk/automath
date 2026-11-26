import SineInterpretation

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

/-- The denominator product controls the separation of two distinct rationals. -/
theorem rational_pole_separation {a b : ℚ} (hab : a ≠ b) :
    1 / ((a.den:ℝ)*(b.den:ℝ)) ≤ |(a:ℝ)-(b:ℝ)| := by
  have hne : a.num*(b.den:ℤ) - b.num*(a.den:ℤ) ≠ 0 := by
    intro h
    exact hab (Rat.eq_iff_mul_eq_mul.mpr (sub_eq_zero.mp h))
  have hZ : (1:ℤ) ≤ |a.num*(b.den:ℤ) - b.num*(a.den:ℤ)| := by
    have h : 0 < |a.num*(b.den:ℤ) - b.num*(a.den:ℤ)| := abs_pos.mpr hne
    omega
  have hR : (1:ℝ) ≤ |(a.num:ℝ)*(b.den:ℝ) - (b.num:ℝ)*(a.den:ℝ)| := by
    exact_mod_cast hZ
  have ha : (0:ℝ)<a.den := by exact_mod_cast a.den_pos
  have hb : (0:ℝ)<b.den := by exact_mod_cast b.den_pos
  rw [rat_cast_num_div_den a,rat_cast_num_div_den b,
    div_sub_div _ _ ha.ne' hb.ne',abs_div,abs_of_pos (mul_pos ha hb)]
  exact div_le_div_of_nonneg_right (by simpa only [mul_comm (b.num:ℝ) (a.den:ℝ)] using hR) (mul_nonneg ha.le hb.le)

/-- Every interior rational pole is at least 1/q from either endpoint. -/
theorem rational_pole_endpoint_separation (a : ℚ) (ha : a ∈ Icc (0:ℚ) 1) :
    (a = 0 ∨ 1/(a.den:ℝ) ≤ (a:ℝ)) ∧ (a = 1 ∨ 1/(a.den:ℝ) ≤ 1-(a:ℝ)) := by
  constructor
  · by_cases h : a=0
    · exact Or.inl h
    · right
      have hh := rational_pole_separation h
      rw [Rat.den_zero,Rat.cast_zero,Nat.cast_one,mul_one,sub_zero,
        abs_of_nonneg (by exact_mod_cast ha.1)] at hh
      exact hh
  · by_cases h : a=1
    · exact Or.inl h
    · right
      have hh := rational_pole_separation h
      rw [Rat.den_one,Rat.cast_one,Nat.cast_one,mul_one,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast ha.2))] at hh
      linarith

noncomputable def gridGap (N : ℕ) : ℝ := 1 / (4*(N:ℝ)^2)

/-- Poles in a finite Farey grid admit disjoint neighborhoods of a uniform radius. -/
theorem gridGap_disjoint {N : ℕ} (hN : 0<N) :
    PairwiseDisjoint (↑(prefixPoles N) : Set ℝ) (fun a => poleInterval a (gridGap N)) := by
  intro a ha b hb hab
  change a ∈ prefixPoles N at ha
  change b ∈ prefixPoles N at hb
  rw [← prefixRationalPoles_cast N] at ha hb
  obtain ⟨r,hr,har⟩ := Finset.mem_map.mp ha
  obtain ⟨s,hs,hbs⟩ := Finset.mem_map.mp hb
  change (r:ℝ)=a at har
  change (s:ℝ)=b at hbs
  have hne : r ≠ s := fun h => hab (har.symm.trans (h ▸ hbs))
  have h₁ : (r.den:ℝ)≤N := by exact_mod_cast ((prefixRationalPoles_mem N r).1 hr).2
  have h₂ : (s.den:ℝ)≤N := by exact_mod_cast ((prefixRationalPoles_mem N s).1 hs).2
  have hD : (r.den:ℝ)*(s.den:ℝ) ≤ (N:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hS := (one_div_le_one_div_of_le (by positivity) hD).trans (rational_pole_separation hne)
  rw [har,hbs] at hS
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  have h₃ : |x-a| < gridGap N := abs_lt.mpr ⟨by linarith [hxa.2.1],by linarith [hxa.2.2]⟩
  have h₄ : |x-b| < gridGap N := abs_lt.mpr ⟨by linarith [hxb.2.1],by linarith [hxb.2.2]⟩
  have hT : |a-b| ≤ |x-a|+|x-b| := by
    have h := abs_sub_le a x b
    rwa [abs_sub_comm a x] at h
  have he : 2*gridGap N = (1/((N:ℝ)^2))/2 := by unfold gridGap; ring
  linarith [one_div_nonneg.mpr (sq_nonneg (N:ℝ))]

/-- Relative second-order control of the small-angle sine. -/
theorem sin_relative_bounds {z e : ℝ} (hz : 0<z) (hz₁ : z≤1) (he : z^2/4≤e) :
    (1-e)*z ≤ Real.sin z ∧ Real.sin z ≤ z := by
  constructor
  · have h := Real.sin_gt_sub_cube hz hz₁
    nlinarith [mul_le_mul_of_nonneg_right he hz.le]
  · exact Real.sin_le hz.le

#print axioms rational_pole_separation
#print axioms gridGap_disjoint
#print axioms sin_relative_bounds

theorem gridGap_pos {N : ℕ} (hN : 0<N) : 0<gridGap N := by
  unfold gridGap
  positivity

theorem gridGap_endpoint_ok {N : ℕ} (hN : 0<N) (a : ℝ) (ha : a ∈ prefixPoles N) :
    gridGap N ≤ 1 ∧ (a = 0 ∨ gridGap N ≤ a) ∧ (a = 1 ∨ gridGap N ≤ 1-a) := by
  rw [← prefixRationalPoles_cast N] at ha
  obtain ⟨r,hr,hrc⟩ := Finset.mem_map.mp ha
  change (r:ℝ)=a at hrc
  subst a
  have hD := ((prefixRationalPoles_mem N r).1 hr).2
  have hE := rational_pole_endpoint_separation r ((prefixRationalPoles_mem N r).1 hr).1
  have hN' : (1:ℝ)≤N := by exact_mod_cast hN
  have hN2 : (N:ℝ)≤4*(N:ℝ)^2 := by nlinarith
  have hδ : gridGap N ≤ 1/(r.den:ℝ) := by
    unfold gridGap
    exact one_div_le_one_div_of_le (by positivity) ((by exact_mod_cast hD : (r.den:ℝ)≤N).trans hN2)
  refine ⟨?_,?_,?_⟩
  · unfold gridGap
    exact (div_le_one (by positivity)).2 (hN'.trans hN2)
  · rcases hE.1 with h0|hh
    · left; simp [h0]
    · exact Or.inr (hδ.trans hh)
  · rcases hE.2 with h1|hh
    · left; simp [h1]
    · exact Or.inr (hδ.trans hh)

theorem nearest_grid_rational {N n : ℕ} (hn : 0<n) (hN : n≤N)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    ∃ r : ℚ, r ∈ prefixRationalPoles N ∧ r.den ≤ n ∧
      nearestIntDistance ((n:ℝ)*x) = (n:ℝ)*|x-(r:ℝ)| ∧
      Real.sin (Real.pi*((n:ℝ)*(r:ℝ)))=0 := by
  obtain ⟨hm0,hmn⟩ := round_mul_range n hx
  let m := round ((n:ℝ)*x)
  let r : ℚ := (m:ℚ)/(n:ℚ)
  have hnq : (0:ℚ)<n := by exact_mod_cast hn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hmq0 : (0:ℚ)≤(m:ℚ) := by exact_mod_cast hm0
  have hmqn : (m:ℚ)≤(n:ℚ) := by exact_mod_cast hmn
  have hr : r∈Icc (0:ℚ) 1 := ⟨div_nonneg hmq0 hnq.le, (div_le_one hnq).mpr hmqn⟩
  have hdvd := Rat.den_dvd m (n:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast] at hdvd
  have hD : r.den ∣ n := by
    change ((m:ℚ)/(n:ℚ)).den ∣ n
    exact_mod_cast hdvd
  have hs : Real.sin (Real.pi*((n:ℝ)*(r:ℝ)))=0 := (sine_rat_zero_iff_den_dvd n hn r).mpr hD
  have hdn := Nat.le_of_dvd hn hD
  refine ⟨r,(prefixRationalPoles_mem N r).mpr ⟨hr,hdn.trans hN⟩,hdn,?_,hs⟩
  unfold nearestIntDistance
  change |(n:ℝ)*x-(m:ℝ)| = _
  have hR : (r:ℝ) = (m:ℝ)/(n:ℝ) := by push_cast [r]; rfl
  rw [hR]
  calc
    _ = |(n:ℝ) * (x-(m:ℝ)/(n:ℝ))| := by
      congr 1
      field_simp
      ring
    _ = _ := by rw [abs_mul,abs_of_pos hnR]

#print axioms nearest_grid_rational
end FlintHills
