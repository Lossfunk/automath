import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace RelativeProbe

variable {I : Type*} [Fintype I]
abbrev V (I : Type*) := EuclideanSpace ℝ I

noncomputable def normalized (v : V I) : V I := ‖v‖⁻¹ • v

lemma normalize_unit (v : V I) (hv : v ≠ 0) : ‖normalized v‖ = 1 := by
  have h : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [normalized, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
    inv_mul_cancel₀ h.ne']

lemma normalize_rescale (v : V I) (c : ℝ) (hc : 0 < c) :
    normalized (c • v) = normalized v := by
  unfold normalized
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, mul_inv]
  congr 1
  calc
    _ = ‖v‖⁻¹ * (c⁻¹*c) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc.ne', mul_one]

lemma normalize_close_to_unit (v u : V I) (hu : ‖u‖=1) (ε : ℝ) (hε : ε<1)
    (h : ‖v-u‖≤ε) : v ≠ 0 ∧ ‖normalized v-u‖ ≤ 2*ε := by
  have hr := (abs_norm_sub_norm_le v u).trans h
  rw [hu] at hr
  have hp : 0 < ‖v‖ := by have hh := (abs_le.mp hr).1; linarith
  have he : ‖normalized v-v‖ = |1-‖v‖| := by
    have hvdiff : normalized v-v = (‖v‖⁻¹-1)•v := by rw [normalized,sub_smul,one_smul]
    rw [hvdiff,norm_smul,Real.norm_eq_abs]
    calc
      _ = |(‖v‖⁻¹-1)*‖v‖| := by rw [abs_mul,abs_of_pos hp]
      _ = _ := by rw [sub_mul,inv_mul_cancel₀ hp.ne',one_mul]
  refine ⟨norm_pos_iff.mp hp,?_⟩
  calc
    _ = ‖(normalized v-v)+(v-u)‖ := by congr 1; abel
    _ ≤ ‖normalized v-v‖ + ‖v-u‖ := norm_add_le _ _
    _ ≤ ε+ε := add_le_add (by rwa [he, abs_sub_comm]) h
    _ = _ := by ring

lemma observed_direction (v u : V I) (hu : ‖u‖=1) (c ε : ℝ) (hc : 0<c) (hε : ε<1)
    (h : ‖v-c•u‖≤ε*c) : v ≠ 0 ∧ ‖normalized v-u‖≤2*ε := by
  let w : V I := c⁻¹ • v
  have hw : ‖w-u‖≤ε := by
    have he : w-u = c⁻¹ • (v-c•u) := by
      unfold w
      rw [smul_sub,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
    calc
      _ ≤ c⁻¹*(ε*c) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
      _ = ε := by field_simp
  obtain ⟨hn,hnorm⟩ := normalize_close_to_unit w u hu ε hε hw
  refine ⟨fun hz => hn (by simp [w,hz]),?_⟩
  rwa [show normalized w = normalized v from normalize_rescale v c⁻¹ (inv_pos.mpr hc)] at hnorm

lemma norm_sq_sum (v : V I) : ‖v‖^2 = ∑ i, (v i)^2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : I => ℝ) v

lemma abs_coordinate_error_le (v u : V I) :
    (∑ i, (|u i|-|v i|)^2) ≤ ‖v-u‖^2 := by
  rw [norm_sq_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := abs_norm_sub_norm_le (u i) (v i)
  simp only [Real.norm_eq_abs] at h
  have h' : |(|u i|-|v i|)| ≤ |(v-u) i| := by
    change _ ≤ |v i-u i|
    rwa [abs_sub_comm (v i) (u i)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h' 2

noncomputable def badCoordinates (u v : V I) (t : ℝ) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => v i=0 ∨ t*|v i| < |(|u i|-|v i|)|)

lemma length_squared_bad_mass (v u : V I) (E t : ℝ) (hE : 0≤E) (ht : 0<t)
    (hclose : ‖v-u‖ ≤ E) :
    (∑ i ∈ badCoordinates u v t, (v i)^2) ≤ E^2/t^2 := by
  classical
  have hmain : (∑ i ∈ badCoordinates u v t, t^2*(v i)^2) ≤ E^2 := by
    calc
      _ ≤ ∑ i ∈ badCoordinates u v t, (|u i|-|v i|)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : v i=0 ∨ t*|v i| < |(|u i|-|v i|)| := (Finset.mem_filter.mp hi).2
        rcases hi' with hz|hp
        · simp [hz,sq_nonneg]
        · have hh := pow_le_pow_left₀ (by positivity : 0≤t*|v i|) hp.le 2
          simpa only [mul_pow,sq_abs] using hh
      _ ≤ ∑ i, (|u i|-|v i|)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ ‖v-u‖^2 := abs_coordinate_error_le v u
      _ ≤ E^2 := pow_le_pow_left₀ (norm_nonneg _) hclose 2
  rw [← Finset.mul_sum,mul_comm] at hmain
  exact (le_div_iff₀ (by positivity : 0<t^2)).mpr hmain

noncomputable def traceEstimate (v : V I) (i : I) (reply : V I) : ℝ :=
  ‖reply‖ / |v i|

lemma column_ratio_bound (lam ρ t : ℝ) (hlam : 0<lam) (hρ : 0≤ρ) (hρ1 : ρ≤1)
    (u v : V I) (hu : ‖u‖=1) (i : I) (hi : i ∉ badCoordinates u v t) (y : V I)
    (herr : ‖y-(lam*u i)•u‖ ≤ ρ*‖(lam*u i)•u‖) :
    (1-ρ)*(1-t)*lam ≤ traceEstimate v i y ∧
      traceEstimate v i y ≤ (1+ρ)*(1+t)*lam := by
  classical
  have hne : v i ≠ 0 := fun hz => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hz⟩)
  have hnear : |(|u i|-|v i|)| ≤ t*|v i| := by
    exact le_of_not_gt (fun hh => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hh⟩))
  have hy := (abs_norm_sub_norm_le y ((lam*u i)•u)).trans herr
  have hu' : ‖(lam*u i)•u‖=lam*|u i| := by
    rw [norm_smul, Real.norm_eq_abs,abs_mul,abs_of_pos hlam,hu,mul_one]
  rw [hu'] at hy
  have hnear' := abs_le.mp hnear
  have hy' := abs_le.mp hy
  have h1 : (1-t)*|v i|≤|u i| := by linarith [hnear'.1]
  have h2 : |u i|≤(1+t)*|v i| := by linarith [hnear'.2]
  have h3 : (1-ρ)*(lam*|u i|)≤‖y‖ := by linarith [hy'.1]
  have h4 : ‖y‖≤(1+ρ)*(lam*|u i|) := by linarith [hy'.2]
  have hv : 0 < |v i| := abs_pos.mpr hne
  unfold traceEstimate
  constructor
  · rw [le_div_iff₀ hv]
    have hh := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (sub_nonneg.mpr hρ1) hlam.le)
    nlinarith
  · rw [div_le_iff₀ hv]
    have hh := mul_le_mul_of_nonneg_left h2
      (show 0≤(1+ρ)*lam by positivity)
    nlinarith

noncomputable def failureSet (v : V I) (lam : ℝ) (reply : I → V I) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ¬ |traceEstimate v i (reply i)-lam| ≤ (3/20)*lam)

theorem two_query_certificate (lam c : ℝ) (hlam : 0<lam) (hc : 0<c) (u first : V I)
    (hu : ‖u‖=1) (hfirst : ‖first-c•u‖ ≤ c/64)
    (reply : I → V I) (hreply : ∀ i, ‖reply i - (lam*u i)•u‖ ≤ ‖(lam*u i)•u‖/64) :
    (∑ i : I, (normalized first i)^2) = 1 ∧
      (∑ i ∈ failureSet (normalized first) lam reply, (normalized first i)^2) ≤ 1/16 := by
  classical
  let v := normalized first
  have hfirst' : ‖first-c•u‖ ≤ (1/64:ℝ)*c := by linarith
  obtain ⟨hf0,hf1⟩ := observed_direction first u hu c (1/64) hc (by norm_num) hfirst'
  have hv : ‖v‖=1 := normalize_unit first hf0
  refine ⟨by rw [← norm_sq_sum, hv]; norm_num,?_⟩
  have hbad := length_squared_bad_mass v u (2*(1/64)) (1/8) (by norm_num) (by norm_num) hf1
  norm_num at hbad
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := badCoordinates u v (1/8)) ?_
    (fun _ _ _ => sq_nonneg _)) hbad
  intro i hi
  by_contra hn
  have hnoise : ‖reply i-(lam*u i)•u‖ ≤ (1/64:ℝ)*‖(lam*u i)•u‖ := by linarith [hreply i]
  obtain ⟨hlower,hupper⟩ := column_ratio_bound lam (1/64) (1/8) hlam (by norm_num) (by norm_num)
    u v hu i hn (reply i) hnoise
  apply (Finset.mem_filter.mp hi).2
  change |traceEstimate v i (reply i)-lam| ≤ (3/20)*lam
  apply abs_le.mpr
  norm_num at hlower hupper
  constructor <;> linarith

#print axioms two_query_certificate
end RelativeProbe
