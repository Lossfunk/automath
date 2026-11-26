import GaussianSchedule
import ResistanceBounds
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

namespace BradleyTerryA
open MeasureTheory ProbabilityTheory
open BradleyTerryVarianceSchedule (stdNormal stdNormal_mgf weight)
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def iidGaussian (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi fun _ => stdNormal

instance : IsProbabilityMeasure (iidGaussian V) := by unfold iidGaussian; infer_instance

lemma coord_map (i : V) : (iidGaussian V).map (fun x => x i) = stdNormal := by
  classical
  ext t ht
  rw [Measure.map_apply (measurable_pi_apply i) ht]
  let f : V → Set ℝ := fun j => if j=i then t else Set.univ
  have E : (fun x : V → ℝ => x i) ⁻¹' t = Set.univ.pi f := by
    ext x
    constructor
    · intro hx j _
      by_cases hj : j=i
      · subst j; simpa [f] using hx
      · simp [f,hj]
    · intro h
      simpa [f] using h i (Set.mem_univ i)
  rw [E, iidGaussian, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp [f]
  · intro j _ hj; simp [f,hj]
  · simp

lemma coords_indep : iIndepFun (fun i : V => fun p : V → ℝ => p i) (iidGaussian V) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr
  simp only [coord_map]
  change Measure.map id (iidGaussian V) = _
  rw [Measure.map_id]
  rfl

lemma coord_mgf (i : V) (t : ℝ) :
    mgf (fun p : V → ℝ => p i) (iidGaussian V) t = Real.exp (t^2/2) := by
  simpa using (mgf_gaussianReal (μ:=0) (v:=1) (coord_map i) t)

lemma two_coord_mgf (i j : V) (hij : i ≠ j) (a b t : ℝ) :
    mgf (fun p : V → ℝ => a*p i+b*p j) (iidGaussian V) t =
      Real.exp ((a^2+b^2)*t^2/2) := by
  let f (k : V) (p : V → ℝ) := (if k=i then a else b)*p k
  have hfi : iIndepFun f (iidGaussian V) :=
    coords_indep.comp (fun k (x : ℝ) => (if k=i then a else b)*x)
      (fun _ => measurable_const.mul measurable_id)
  have hfm (k : V) : Measurable (f k) := measurable_const.mul (measurable_pi_apply k)
  have H := hfi.mgf_sum (t:=t) hfm ({i,j} : Finset V)
  have X : (∑ k ∈ ({i,j} : Finset V), f k) = fun p => a*p i+b*p j := by
    funext p
    simp [f,hij,hij.symm, Pi.add_apply]
  rw [X, Finset.prod_insert (by simp [hij]), Finset.prod_singleton] at H
  rw [H]
  have h₁ (k : V) (c : ℝ) :
      mgf (fun p : V → ℝ => c*p k) (iidGaussian V) t = Real.exp ((t*c)^2/2) := by
    rw [← coord_mgf k (t*c)]
    unfold mgf
    simp only [mul_assoc]
  simp only [f, if_true, if_neg hij.symm, h₁]
  rw [← Real.exp_add]
  congr 1
  ring


lemma resistance_measurable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω]
    (E : Ω → (V → ℝ) → ℝ) (hub : V) (c : Ω → V → ℝ)
    (hc0 : ∀ p i, 0 ≤ c p i) (hc : ∀ p i, i ≠ hub → 0 < c p i)
    (hE : ∀ p z, starEnergy hub (c p) z ≤ E p z)
    (hcont : ∀ z, Continuous (fun p => E p z)) (i j : V) :
    Measurable (fun p => resistance (E p) i j) := by
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  have HB (p : Ω) := resistance_star_bdd (hc0 p) (hc p) (hE p) i j
  have HW (p : Ω) : t < resistance (E p) i j ↔ t < 0 ∨
      ∃ z : V → ℝ, t < (z i-z j)^2 / E p z := by
    unfold resistance
    rw [lt_csSup_iff (HB p) ⟨0, Set.mem_insert _ _⟩]
    constructor
    · rintro ⟨a, ha, h⟩
      rcases ha with rfl | ⟨z, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨z,h⟩
    · rintro (h | ⟨z,h⟩)
      · exact ⟨0,Set.mem_insert _ _,h⟩
      · exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_range_self z),h⟩
  by_cases ht : t < 0
  · have HH : {p | t < resistance (E p) i j} = Set.univ :=
      Set.eq_univ_of_forall fun p => (HW p).2 (Or.inl ht)
    change IsOpen {p | t < resistance (E p) i j}
    rw [HH]
    exact isOpen_univ
  · have HX : {p | t < resistance (E p) i j} =
      ⋃ z : V → ℝ, {p | t < (z i-z j)^2 / E p z} := by
      ext p
      simp [HW p, ht]
    change IsOpen {p | t < resistance (E p) i j}
    rw [HX]
    apply isOpen_iUnion
    intro z
    have Hq : Continuous (fun p => (z i-z j)^2 / E p z) := by
      by_cases hz : (z i-z j)^2 = 0
      · simpa [hz] using (continuous_const : Continuous (fun _ : Ω => (0:ℝ)))
      · apply continuous_const.div (hcont z)
        intro p H
        have hp := star_path_energy (hc0 p) (hc p) i j z
        by_cases hstar : starEnergy hub (c p) z = 0
        · rw [hstar,mul_zero] at hp
          exact hz (le_antisymm hp (sq_nonneg _))
        · have H0 : 0 ≤ starEnergy hub (c p) z :=
            Finset.sum_nonneg fun k _ => mul_nonneg (hc0 p k) (sq_nonneg _)
          have HF := (lt_of_le_of_ne H0 (Ne.symm hstar)).trans_le (hE p z)
          exact HF.ne' H
    exact isOpen_lt continuous_const Hq


lemma two_coord_exp_integrable (i j : V) (hij : i ≠ j) (a b : ℝ) :
    Integrable (fun p : V → ℝ => Real.exp (a*p i+b*p j)) (iidGaussian V) := by
  by_contra H
  have F := integral_undef H
  have G := two_coord_mgf i j hij a b 1
  simp only [mgf,one_mul] at G
  rw [F] at G
  exact (Real.exp_pos _).ne' G.symm

lemma exp_coord_integrable (i : V) (a : ℝ) :
    Integrable (fun p : V → ℝ => Real.exp (a*p i)) (iidGaussian V) := by
  by_contra H
  have F := integral_undef H
  change mgf (fun p : V → ℝ => p i) (iidGaussian V) a = 0 at F
  rw [coord_mgf] at F
  exact (Real.exp_pos _).ne' F

lemma inverse_weight (d : ℝ) : 1 / weight d = 2 + Real.exp d + Real.exp (-d) := by
  unfold weight
  have X (d : ℝ) :
      1 / (Real.exp (-d) / (1 + Real.exp (-d))^2) =
      2 + Real.exp d + Real.exp (-d) := by
    rw [Real.exp_neg]
    field_simp
    ring
  rw [X]
  by_cases h : 0 ≤ d
  · simp [abs_of_nonneg h]
  · rw [abs_of_nonpos (le_of_not_ge h), neg_neg]
    ring

lemma inverse_contrast_integrable (i j : V) (hij : i ≠ j) (a b : ℝ) :
    Integrable (fun p : V → ℝ => 1 / weight (a*p i + b*p j)) (iidGaussian V) := by
  simp_rw [inverse_weight, show ∀ (p : V → ℝ), -(a*p i+b*p j) = (-a)*p i+(-b)*p j by intro; ring]
  exact ((integrable_const (2:ℝ)).add (two_coord_exp_integrable i j hij a b)).add
    (two_coord_exp_integrable i j hij (-a) (-b))

lemma inverse_contrast_mean (i j : V) (hij : i ≠ j) (a b : ℝ) :
    (∫ p : V → ℝ, 1 / weight (a*p i+b*p j) ∂iidGaussian V) =
      2 + 2 * Real.exp ((a^2+b^2)/2) := by
  simp_rw [inverse_weight, show ∀ (p : V → ℝ), -(a*p i+b*p j) = (-a)*p i+(-b)*p j by intro; ring]
  have M (a b : ℝ) :
      (∫ p : V → ℝ, Real.exp (a*p i+b*p j) ∂iidGaussian V) =
        Real.exp ((a^2+b^2)/2) := by
    simpa [mgf] using two_coord_mgf i j hij a b 1
  have H := integral_add ((integrable_const (μ := iidGaussian V) (2:ℝ)).add
    (two_coord_exp_integrable i j hij a b)) (two_coord_exp_integrable i j hij (-a) (-b))
  have H' := integral_add (integrable_const (μ := iidGaussian V) (2:ℝ))
    (two_coord_exp_integrable i j hij a b)
  change (∫ p : V → ℝ, 2+Real.exp (a*p i+b*p j)+Real.exp ((-a)*p i+(-b)*p j) ∂iidGaussian V) = _
  calc
    _ = (∫ p : V → ℝ, (2:ℝ) ∂iidGaussian V) +
        (∫ p : V → ℝ, Real.exp (a*p i+b*p j) ∂iidGaussian V) +
        (∫ p : V → ℝ, Real.exp ((-a)*p i+(-b)*p j) ∂iidGaussian V) :=
      H.trans (congrArg (fun l => l + _) H')
    _ = _ := by rw [M, M, integral_const]; simp [Measure.real]; ring


noncomputable def centerVar (f : (V → ℝ) → ℝ) : ℝ :=
  ∫ ω, (f ω - ∫ q, f q ∂iidGaussian V)^2 ∂iidGaussian V

omit [DecidableEq V] in
lemma two_coord_center_variance (i j : V) (hij : i ≠ j) (a b : ℝ) :
    centerVar (fun p : V → ℝ => a*p i+b*p j) = a^2+b^2 := by
  classical
  let f (p : V → ℝ) := a*p i+b*p j
  let k := a^2+b^2
  have Hm : mgf f (iidGaussian V) = fun t => Real.exp (k*t^2/2) := by
    funext t
    exact two_coord_mgf i j hij a b t
  have Hset : integrableExpSet f (iidGaussian V) = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true]
    change Integrable (fun p => Real.exp (t*f p)) (iidGaussian V)
    by_contra hn
    have h := integral_undef hn
    change mgf f (iidGaussian V) t = 0 at h
    rw [Hm] at h
    exact (Real.exp_pos _).ne' h
  have HI : (0:ℝ) ∈ interior (integrableExpSet f (iidGaussian V)) := by rw [Hset,interior_univ]; trivial
  have Hc : cgf f (iidGaussian V) = fun t => k*t^2/2 := by
    funext t
    rw [cgf,Hm,Real.log_exp]
  have Hd : deriv (cgf f (iidGaussian V)) = fun t => k*t := by
    rw [Hc]
    funext t
    have hh := (((hasDerivAt_id t).pow 2).const_mul k).div_const 2
    convert hh.deriv using 1
    simp [id]
    ring
  have hm : (∫ q, f q ∂iidGaussian V) = 0 := by
    rw [← deriv_mgf_zero HI,Hm]
    have H := (Real.hasDerivAt_exp _).comp (0:ℝ)
      ((((hasDerivAt_id (0:ℝ)).pow 2).const_mul k).div_const 2)
    simpa using H.deriv
  have H := iteratedDeriv_two_cgf_eq_integral HI
  rw [show iteratedDeriv 2 (cgf f (iidGaussian V)) = deriv (deriv (cgf f (iidGaussian V))) by
    rw [iteratedDeriv_succ]; simp only [iteratedDeriv_one]] at H
  have hk : deriv (fun t : ℝ => k*t) 0 = k := by
    simpa [id] using ((hasDerivAt_id (0:ℝ)).const_mul k).deriv
  rw [Hd, hk, Hm] at H
  simp at H
  change centerVar f = _
  unfold centerVar
  rw [hm]
  simpa [k] using H.symm

#print axioms two_coord_center_variance
#print axioms inverse_contrast_mean

end BradleyTerryA
