import GaussianMoments
namespace BradleyTerryA
open MeasureTheory ProbabilityTheory
open BradleyTerryVarianceSchedule (weight weight_pos weight_le weight_cont)
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Sample (V : Type*) := Option V → ℝ
noncomputable def size (V : Type*) [Fintype V] : ℝ := Fintype.card V
noncomputable def limitMass (V : Type*) [Fintype V] (s : ℝ) : ℝ :=
  (s^2+1)/(s^2+size V)
noncomputable def incidentMass (V : Type*) [Fintype V] (s : ℝ) : ℝ := limitMass V s / size V
noncomputable def stableMass (V : Type*) [Fintype V] (s : ℝ) : ℝ := 2/(size V * (s^2+size V))

omit [DecidableEq V] in
lemma size_pos (h : 1 < size V) : 0 < size V := lt_trans zero_lt_one h
omit [DecidableEq V] in
lemma incident_pos (h : 1 < size V) (s : ℝ) : 0 < incidentMass V s := by
  have := size_pos h
  unfold incidentMass limitMass
  positivity
omit [DecidableEq V] in
lemma stable_pos (h : 1 < size V) (s : ℝ) : 0 < stableMass V s := by
  have := size_pos h
  unfold stableMass
  positivity

noncomputable def pq (s : ℝ) (p : Sample V) (i : V) : ℝ :=
  incidentMass V s * weight (p (some i)-s*p none)
noncomputable def fullModel (s : ℝ) (p : Sample V) :=
  fullEnergy (fun i j => stableMass V s * weight (p (some i)-p (some j))) (pq s p)

noncomputable def hubC (h : V) (s : ℝ) (p : Sample V) : Option V → ℝ
  | none => (1/2) * weight (p (some h)-s*p none)
  | some i => if i=h then 0 else (1/(2*(size V-1)))*weight (p (some i)-p (some h))

noncomputable def hubModel (h : V) (s : ℝ) (p : Sample V) := starEnergy (some h) (hubC h s p)

omit [DecidableEq V] in
lemma pq_pos (h : 1 < size V) (s : ℝ) (p : Sample V) (i : V) : 0 < pq s p i :=
  mul_pos (incident_pos h s) (weight_pos _)

lemma hubC_pos (h : V) (hn : 1 < size V) (s : ℝ) (p : Sample V) (i : Option V) (hi : i ≠ some h) :
    0 < hubC h s p i := by
  cases i with
  | none => exact mul_pos (by norm_num) (weight_pos _)
  | some i =>
    have H : i ≠ h := by intro H; exact hi (congrArg some H)
    simp only [hubC,H,if_false]
    exact mul_pos (div_pos zero_lt_one (mul_pos (by norm_num) (sub_pos.mpr hn))) (weight_pos _)

lemma hubC_nonneg (h : V) (hn : 1 < size V) (s : ℝ) (p : Sample V) (i : Option V) :
    0 ≤ hubC h s p i := by
  by_cases hi : i=some h
  · subst i; simp [hubC]
  · exact (hubC_pos h hn s p i hi).le

omit [DecidableEq V] in
lemma fullModel_dominates (hn : 1 < size V) (s : ℝ) (p : Sample V) (z : Option V → ℝ) :
    starEnergy none (fun k => k.elim 0 (pq s p)) z ≤ fullModel s p z :=
  fullEnergy_dominates (fun _ _ => mul_nonneg (stable_pos hn s).le (weight_pos _).le) z

omit [DecidableEq V] in
lemma fullStar_pos (hn : 1 < size V) (s : ℝ) (p : Sample V) (i : Option V) (hi : i ≠ none) :
    0 < i.elim 0 (pq s p) := by
  cases i with | none => contradiction | some i => exact pq_pos hn s p i

omit [DecidableEq V] in
lemma fullStar_nonneg (hn : 1 < size V) (s : ℝ) (p : Sample V) (i : Option V) :
    0 ≤ i.elim 0 (pq s p) := by
  cases i with | none => exact le_rfl | some i => exact (pq_pos hn s p i).le

lemma fullRisk_measurable (hn : 1 < size V) (s : ℝ) :
    Measurable (fun p : Sample V => pairRisk (fullModel s p)) := by
  unfold pairRisk
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  apply resistance_measurable (fullModel s) none (fun p k => k.elim 0 (pq s p))
    (fullStar_nonneg hn s) (fullStar_pos hn s) (fullModel_dominates hn s)
  intro z
  unfold fullModel fullEnergy pq
  have H (i j : Option V) (a : ℝ) :
      Continuous (fun p : Sample V => weight (p i - a*p j)) := by
    apply weight_cont.comp
    fun_prop
  have HH : Continuous (fun p : Sample V =>
      (∑ i : V, ∑ j : V, stableMass V s * weight (p (some i) - p (some j)) *
        (z (some i)-z (some j))^2)) := by
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    simpa using ((continuous_const.mul (H (some i) (some j) 1)).mul continuous_const)
  apply (HH.div_const 2).add
  apply continuous_finset_sum
  intro i _
  exact (continuous_const.mul (H (some i) none s)).mul continuous_const

lemma hubRisk_measurable (h : V) (hn : 1 < size V) (s : ℝ) :
    Measurable (fun p : Sample V => pairRisk (hubModel h s p)) := by
  unfold pairRisk
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  apply resistance_measurable (hubModel h s) (some h) (hubC h s)
    (hubC_nonneg h hn s) (hubC_pos h hn s) (fun _ _ => le_rfl)
  intro z
  unfold hubModel starEnergy
  apply continuous_finset_sum
  intro i _
  suffices H : Continuous (fun p : Sample V => hubC h s p i) from H.mul continuous_const
  cases i with
  | none =>
    simp only [hubC]
    apply continuous_const.mul
    apply weight_cont.comp
    fun_prop
  | some i =>
    by_cases hi : i=h
    · simpa [hubC,hi] using (continuous_const : Continuous (fun _ : Sample V => (0:ℝ)))
    · simp only [hubC,hi,if_false]
      apply continuous_const.mul
      apply weight_cont.comp
      fun_prop


lemma inverse_scaled_int (i j : Option V) (hij : i ≠ j) (a b k : ℝ) :
    Integrable (fun p : Sample V => 1/(k*weight (a*p i+b*p j))) (iidGaussian (Option V)) := by
  simpa [one_div, mul_inv, mul_comm] using (inverse_contrast_integrable i j hij a b).const_mul (1/k)

lemma inverse_scaled_mean (i j : Option V) (hij : i ≠ j) (a b k : ℝ) :
    (∫ p : Sample V, 1/(k*weight (a*p i+b*p j)) ∂iidGaussian (Option V)) =
      (1/k)*(2 + 2 * Real.exp ((a^2+b^2)/2)) := by
  rw [← inverse_contrast_mean i j hij a b, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by simp [one_div, mul_inv, mul_comm]

lemma fullLeaf_integrable (s : ℝ) (i : Option V) :
    Integrable (fun p : Sample V => leafResistance none (fun k => k.elim 0 (pq s p)) i)
      (iidGaussian (Option V)) := by
  cases i with
  | none => simp only [leafResistance, if_true]; exact integrable_const _
  | some i =>
    simpa [leafResistance,pq,sub_eq_add_neg] using
      inverse_scaled_int (some i) (none : Option V) (by simp) 1 (-s) (incidentMass V s)

lemma hubLeaf_integrable (h : V) (s : ℝ) (i : Option V) :
    Integrable (fun p : Sample V => leafResistance (some h) (hubC h s p) i)
      (iidGaussian (Option V)) := by
  cases i with
  | none =>
    simpa [leafResistance,hubC,sub_eq_add_neg] using
      inverse_scaled_int (some h) (none : Option V) (by simp) 1 (-s) (1/2)
  | some i =>
    by_cases H : i=h
    · subst i
      simp only [leafResistance, if_true]; exact integrable_const _
    · simpa [leafResistance,hubC,H,sub_eq_add_neg] using
        inverse_scaled_int (some i) (some h) (by simpa using H) 1 (-1) (1/(2*(size V-1)))

lemma risk_nonneg {α : Type*} [Fintype α] [DecidableEq α] (hub : α) (c : α → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i ≠ hub, 0 < c i)
    (E : (α → ℝ) → ℝ) (hE : ∀ z, starEnergy hub c z ≤ E z) :
    0 ≤ pairRisk E := by
  unfold pairRisk
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    resistance_nonneg (resistance_star_bdd hc0 hc hE i j)

lemma fullRisk_integrable (hn : 1 < size V) (s : ℝ) :
    Integrable (fun p : Sample V => pairRisk (fullModel s p)) (iidGaussian (Option V)) := by
  have INT : Integrable (fun p : Sample V => ∑ i, leafResistance none (fun k => k.elim 0 (pq s p)) i)
      (iidGaussian (Option V)) := integrable_finset_sum _ (fun i _ => fullLeaf_integrable s i)
  apply INT.mono' (fullRisk_measurable hn s).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p => by
    have H := risk_nonneg none _ (fullStar_nonneg hn s p) (fullStar_pos hn s p) _ (fullModel_dominates hn s p)
    rw [Real.norm_of_nonneg H]
    exact pairRisk_le_star (fullStar_nonneg hn s p) (fullStar_pos hn s p) (fullModel_dominates hn s p))

lemma hubRisk_integrable (h : V) (hn : 1 < size V) (s : ℝ) :
    Integrable (fun p : Sample V => pairRisk (hubModel h s p)) (iidGaussian (Option V)) := by
  have INT : Integrable (fun p : Sample V => ∑ i, leafResistance (some h) (hubC h s p) i)
      (iidGaussian (Option V)) := integrable_finset_sum _ (fun i _ => hubLeaf_integrable h s i)
  apply INT.mono' (hubRisk_measurable h hn s).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p => by
    have H := risk_nonneg (some h) _ (hubC_nonneg h hn s p) (hubC_pos h hn s p) _ (fun _ => le_rfl)
    change ‖pairRisk (starEnergy (some h) (hubC h s p))‖ ≤ _
    rw [Real.norm_of_nonneg H]
    exact pairRisk_le_star (hubC_nonneg h hn s p) (hubC_pos h hn s p) (fun _ => le_rfl))

noncomputable def fullRisk (V : Type*) [Fintype V] (s : ℝ) : ℝ :=
  ∫ p : Sample V, pairRisk (fullModel s p) ∂iidGaussian (Option V)
noncomputable def hubRisk (h : V) (s : ℝ) : ℝ :=
  ∫ p : Sample V, pairRisk (hubModel h s p) ∂iidGaussian (Option V)


noncomputable def stableConstant : ℝ := 4+4*Real.exp 1
noncomputable def specialConstant : ℝ := 4+4*Real.exp (1/2)

lemma hub_leaf_none_mean (h : V) (s : ℝ) :
    (∫ p : Sample V, leafResistance (some h) (hubC h s p) none ∂iidGaussian (Option V))
      ≤ specialConstant * Real.exp (s^2/2) := by
  have H := inverse_scaled_mean (some h) (none : Option V) (by simp) 1 (-s) (1/2)
  have Z : ((1:ℝ)^2 + (-s)^2)/2 = 1/2+s^2/2 := by ring
  rw [Z, Real.exp_add] at H
  simp only [one_div, inv_inv] at H
  have K : (∫ p : Sample V, leafResistance (some h) (hubC h s p) none ∂iidGaussian (Option V))
      = 2 * (2+2*(Real.exp (1/2)*Real.exp (s^2/2))) := by
    simpa [leafResistance,hubC,sub_eq_add_neg,one_div] using H
  rw [K]
  unfold specialConstant
  linarith [Real.one_le_exp_iff.mpr (show 0 ≤ s^2/2 by positivity)]

lemma hub_leaf_some_mean (h i : V) (hn : 1 < size V) (s : ℝ) :
    (∫ p : Sample V, leafResistance (some h) (hubC h s p) (some i) ∂iidGaussian (Option V))
      ≤ stableConstant * size V := by
  by_cases H : i=h
  · simp only [leafResistance, H, if_true, integral_zero]
    unfold stableConstant
    have := size_pos hn
    positivity
  · have H' := inverse_scaled_mean (some i) (some h) (by simpa using H) 1 (-1) (1/(2*(size V-1)))
    have Z : ((1:ℝ)^2 + (-1)^2)/2 = 1 := by norm_num
    rw [Z] at H'
    have K : (∫ p : Sample V, leafResistance (some h) (hubC h s p) (some i) ∂iidGaussian (Option V))
        = (2*(size V-1)) * (2+2*Real.exp 1) := by
      simpa [leafResistance,hubC,H,sub_eq_add_neg,one_div] using H'
    rw [K]
    unfold stableConstant
    linarith [Real.exp_pos 1]

theorem hubRisk_upper (h : V) (hn : 1 < size V) (s : ℝ) :
    hubRisk h s ≤ (stableConstant+specialConstant)*(size V^2 + Real.exp (s^2/2)) := by
  have INT : Integrable (fun p : Sample V => ∑ i, leafResistance (some h) (hubC h s p) i)
      (iidGaussian (Option V)) := integrable_finset_sum _ (fun i _ => hubLeaf_integrable h s i)
  have H := integral_mono (hubRisk_integrable h hn s) INT (fun p =>
    pairRisk_le_star (hubC_nonneg h hn s p) (hubC_pos h hn s p) (fun _ => le_rfl))
  change hubRisk h s ≤ _ at H
  rw [integral_finset_sum _ (fun i _ => hubLeaf_integrable h s i), Fintype.sum_option] at H
  have U := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hub_leaf_some_mean h i hn s)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at U
  change _ ≤ size V * (stableConstant * size V) at U
  have K := hub_leaf_none_mean h s
  have Hs : 0 ≤ specialConstant * size V^2 := by unfold specialConstant; positivity
  have Ht : 0 ≤ stableConstant * Real.exp (s^2/2) := by unfold stableConstant; positivity
  nlinarith only [H,U,K,Hs,Ht]


noncomputable def expScale (s : ℝ) (p : Sample V) : ℝ := Real.exp (s*p none)
noncomputable def expAverage (p : Sample V) : ℝ :=
  (∑ i : V, Real.exp (p (some i))) / size V
noncomputable def normalConst : ℝ := Real.exp (1/2)

omit [DecidableEq V] in
lemma expAverage_pos (hn : 1 < size V) (p : Sample V) : 0 < expAverage p := by
  have H : 0 < Fintype.card V := by
    have H : (0:ℝ) < (Fintype.card V : ℝ) := size_pos hn
    exact_mod_cast H
  haveI : Nonempty V := Fintype.card_pos_iff.mp H
  obtain ⟨i⟩ := ‹Nonempty V›
  unfold expAverage
  exact div_pos ((Real.exp_pos _).trans_le (Finset.single_le_sum
    (f := fun i => Real.exp (p (some i))) (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i))) (size_pos hn)

lemma expScale_int (s : ℝ) : Integrable (expScale (V:=V) s) (iidGaussian (Option V)) :=
  exp_coord_integrable (none : Option V) s

lemma expScale_mean (s : ℝ) :
    (∫ p : Sample V, expScale s p ∂iidGaussian (Option V)) = Real.exp (s^2/2) :=
  coord_mgf (none : Option V) s

lemma expAverage_cross_int (s : ℝ) :
    Integrable (fun p : Sample V => expScale s p*expAverage p) (iidGaussian (Option V)) := by
  have H (i : V) : Integrable (fun p : Sample V => Real.exp (s*p none+p (some i)))
      (iidGaussian (Option V)) := by
    simpa using two_coord_exp_integrable (none : Option V) (some i) (by simp) s 1
  have HS := (integrable_finset_sum Finset.univ (fun i _ => H i)).div_const (size V)
  convert HS using 1
  funext p
  simp only [expAverage, expScale, ← mul_div_assoc, Finset.mul_sum, ← Real.exp_add]

lemma expAverage_cross_mean (hn : 1 < size V) (s : ℝ) :
    (∫ p : Sample V, expScale s p*expAverage p ∂iidGaussian (Option V)) =
      normalConst * Real.exp (s^2/2) := by
  have H (i : V) : Integrable (fun p : Sample V => Real.exp (s*p none+p (some i)))
      (iidGaussian (Option V)) := by
    simpa using two_coord_exp_integrable (none : Option V) (some i) (by simp) s 1
  have M (i : V) : (∫ p : Sample V, Real.exp (s*p none+p (some i)) ∂iidGaussian (Option V)) =
      normalConst * Real.exp (s^2/2) := by
    have A := two_coord_mgf (none : Option V) (some i) (by simp) s 1 1
    simp only [mgf, one_mul, mul_one, one_pow] at A
    rw [show (s^2+1)/2 = 1/2+s^2/2 by ring,Real.exp_add] at A
    exact A
  have E (p : Sample V) : expScale s p * expAverage p =
      (∑ i : V, Real.exp (s*p none+p (some i))) / size V := by
    simp only [expAverage, expScale, ← mul_div_assoc, Finset.mul_sum, ← Real.exp_add]
  simp_rw [E]
  rw [integral_div, integral_finset_sum _ (fun i _ => H i)]
  simp only [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change size V * (normalConst * Real.exp (s^2/2))/size V = _
  rw [mul_comm (size V), mul_div_cancel_right₀ _ (size_pos hn).ne']

omit [DecidableEq V] in
lemma cut_conductance_upper (hn : 1 < size V) (s : ℝ) (p : Sample V) :
    (∑ i, pq s p i) ≤ limitMass V s * (expAverage p / expScale s p) := by
  have A (i : V) : weight (p (some i)-s*p none) ≤ Real.exp (p (some i)-s*p none) :=
    (weight_le _).trans (Real.exp_le_exp.mpr (neg_abs_le _))
  unfold pq
  calc
    _ ≤ ∑ i : V, incidentMass V s * Real.exp (p (some i)-s*p none) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (A i) (incident_pos hn s).le
    _ = _ := by
      simp only [Real.exp_sub, ← Finset.mul_sum, ← Finset.sum_div, incidentMass,
        expAverage, expScale]
      ring

noncomputable def lowerFactor (V : Type*) [Fintype V] (s : ℝ) : ℝ :=
  size V/(size V+1) / limitMass V s

lemma lower_pointwise (hn : 1 < size V) (s : ℝ) (p : Sample V) :
    lowerFactor V s * (expScale s p * (2/normalConst-expAverage p/normalConst^2)) ≤
      pairRisk (fullModel s p) := by
  have hq : 0 < limitMass V s := by unfold limitMass; have := size_pos hn; positivity
  have hn' := size_pos hn
  have hm := expAverage_pos hn p
  have he : 0 < expScale s p := Real.exp_pos _
  have hK : 0 < normalConst := Real.exp_pos _
  have ht := reciprocal_tangent _ _ hm hK
  have hR := pairRisk_cut_lower
    (fun (i j : V) => mul_nonneg (stable_pos hn s).le (weight_pos (p (some i)-p (some j))).le) (pq_pos hn s p)
  change _ ≤ pairRisk (fullModel s p) at hR
  have hD : 0 < ∑ i, pq s p i := by
    have hcard : 0 < Fintype.card V := by
      have H : (0:ℝ) < (Fintype.card V : ℝ) := hn'
      exact_mod_cast H
    haveI : Nonempty V := Fintype.card_pos_iff.mp hcard
    obtain ⟨i⟩ := ‹Nonempty V›
    exact (pq_pos hn s p i).trans_le (Finset.single_le_sum (f := pq s p)
      (fun j _ => (pq_pos hn s p j).le) (Finset.mem_univ i))
  calc
    _ ≤ lowerFactor V s * (expScale s p * (1/expAverage p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht he.le) (by unfold lowerFactor; positivity)
    _ = size V/(size V+1) * (1/(limitMass V s * (expAverage p/expScale s p))) := by
      unfold lowerFactor
      field_simp [hq.ne',hm.ne',he.ne',show size V+1 ≠ 0 by positivity]
      ring
    _ ≤ _ := by
      apply le_trans _ hR
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact one_div_le_one_div_of_le hD (cut_conductance_upper hn s p)

theorem fullRisk_lower (hn : 1 < size V) (s : ℝ) :
    (1/(2*normalConst))*((s^2+size V)/(s^2+1))*Real.exp (s^2/2) ≤ fullRisk V s := by
  let μ := iidGaussian (Option V)
  let f : Sample V → ℝ := expScale s
  let g : Sample V → ℝ := fun p => expScale s p*expAverage p
  let K := normalConst
  let C := lowerFactor V s
  have hK : 0 < K := Real.exp_pos _
  have If : Integrable f μ := expScale_int s
  have Ig : Integrable g μ := expAverage_cross_int s
  have Ia : Integrable (fun p => (2/K)*f p) μ := If.const_mul _
  have Ib : Integrable (fun p => (1/K^2)*g p) μ := Ig.const_mul _
  have I : Integrable (fun p => C*((2/K)*f p-(1/K^2)*g p)) μ := (Ia.sub Ib).const_mul _
  have M := integral_mono I (fullRisk_integrable hn s) (fun p => by
    convert lower_pointwise hn s p using 1
    dsimp [f,g,C,K]
    ring)
  change (∫ p, C*((2/K)*f p-(1/K^2)*g p) ∂μ) ≤ fullRisk V s at M
  rw [integral_const_mul] at M
  have HE : (∫ p, (2/K)*f p-(1/K^2)*g p ∂μ) =
      (2/K)*Real.exp (s^2/2)-(1/K^2)*(K*Real.exp (s^2/2)) := by
    calc
      _ = (∫ p, (2/K)*f p ∂μ) - (∫ p, (1/K^2)*g p ∂μ) := integral_sub Ia Ib
      _ = _ := by
        rw [integral_const_mul, integral_const_mul]
        change (2/K)*(∫ p : Sample V, expScale s p ∂iidGaussian (Option V)) -
          (1/K^2)*(∫ p : Sample V, expScale s p*expAverage p ∂iidGaussian (Option V)) = _
        rw [expScale_mean, expAverage_cross_mean hn]
  rw [HE] at M
  have HS : 0 < size V := size_pos hn
  have H0 : (0:ℝ) ≤ ((s^2+size V)/(s^2+1))*Real.exp (s^2/2)/K := by positivity
  have H1 : (1/2 : ℝ) ≤ size V/(size V+1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have H2 : C*((2/K)*Real.exp (s^2/2)-(1/K^2)*(K*Real.exp (s^2/2))) =
      size V/(size V+1) * (((s^2+size V)/(s^2+1))*Real.exp (s^2/2)/K) := by
    dsimp [C,lowerFactor,limitMass]
    field_simp [hK.ne',show s^2+size V ≠ 0 by positivity,show s^2+1 ≠ 0 by positivity,show size V+1 ≠ 0 by positivity]
    ring
  rw [H2] at M
  calc
    _ = (1/2) * (((s^2+size V)/(s^2+1))*Real.exp (s^2/2)/K) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right H1 H0).trans M


lemma hub_pairRisk_pos (h : V) (hn : 1 < size V) (s : ℝ) (p : Sample V) :
    0 < pairRisk (hubModel h s p) := by
  let E := hubModel h s p
  let c := hubC h s p
  have HB (i j : Option V) := resistance_star_bdd (hubC_nonneg h hn s p) (hubC_pos h hn s p)
    (show ∀ z, starEnergy (some h) c z ≤ E z from fun _ => le_rfl) i j
  have H0 : 0 < E cutPotential := by
    unfold E hubModel starEnergy
    rw [Fintype.sum_option]
    simp [cutPotential, hubC, weight_pos]
  have HR := resistance_lower (HB none (some h)) cutPotential
  have Hpos : 0 < resistance E none (some h) := by
    apply lt_of_lt_of_le _ HR
    simp [cutPotential, H0]
  have RNN (i j : Option V) : 0 ≤ resistance E i j := resistance_nonneg (HB i j)
  have Hsum := Finset.single_le_sum (f:= fun j => resistance E none j)
    (fun j _ => RNN none j) (Finset.mem_univ (some h))
  have Hsum' := Finset.single_le_sum (f:= fun i => ∑ j, resistance E i j)
    (fun i _ => Finset.sum_nonneg fun j _ => RNN i j) (Finset.mem_univ (none : Option V))
  unfold pairRisk
  apply div_pos (Hpos.trans_le (Hsum.trans Hsum'))
  have : Nonempty (Option V) := ⟨none⟩
  positivity

lemma hubRisk_pos (h : V) (hn : 1 < size V) (s : ℝ) : 0 < hubRisk h s := by
  unfold hubRisk
  rw [integral_pos_iff_support_of_nonneg (fun p => (hub_pairRisk_pos h hn s p).le) (hubRisk_integrable h hn s)]
  have H : Function.support (fun p : Sample V => pairRisk (hubModel h s p)) = Set.univ :=
    Set.eq_univ_of_forall fun p => (hub_pairRisk_pos h hn s p).ne'
  rw [H, measure_univ]
  exact zero_lt_one

noncomputable def ratioConstant : ℝ := 4097 * (2*normalConst) * (stableConstant+specialConstant)

lemma ratioConstant_pos : 0 < ratioConstant := by
  unfold ratioConstant normalConst stableConstant specialConstant
  positivity

theorem explicit_unbounded_ratio (n : ℕ) (hn : 2 ≤ n) (h : Fin (n^4)) :
    (n : ℝ)^2 / ratioConstant ≤ fullRisk (Fin (n^4)) n / hubRisk h n := by
  have hnR : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have HN : size (Fin (n^4)) = (n:ℝ)^4 := by
    unfold size
    simp
  have hn' : 1 < size (Fin (n^4)) := by
    rw [HN]
    have H : (2:ℝ)^4 ≤ (n:ℝ)^4 := pow_le_pow_left₀ (by norm_num) hnR 4
    linarith
  have L := fullRisk_lower hn' (n:ℝ)
  have U := hubRisk_upper h hn' (n:ℝ)
  rw [HN] at L U
  have U' : hubRisk h n ≤ (stableConstant+specialConstant) * (Real.exp ((n:ℝ)^2/2) + (n:ℝ)^8) := by
    convert U using 1
    ring
  have H := abstract_ratio (n:ℝ) (2*normalConst) (stableConstant+specialConstant)
    (fullRisk (Fin (n^4)) n) (hubRisk h n)
    (by unfold normalConst; positivity) (by unfold stableConstant specialConstant; positivity) L U'
  exact (le_div_iff₀ (hubRisk_pos h hn' n)).mpr H

#print axioms explicit_unbounded_ratio


def score (s : ℝ) (p : Sample V) (i : Option V) : ℝ :=
  i.elim (s*p none) (fun i => p (some i))

noncomputable def contrastVariance (s : ℝ) (i j : Option V) : ℝ :=
  centerVar (fun p : Sample V => score s p i-score s p j)

omit [DecidableEq V] in
lemma contrastVariance_self (s : ℝ) (i : Option V) : contrastVariance s i i = 0 := by
  simp [contrastVariance,centerVar]

omit [DecidableEq V] in
lemma contrastVariance_stable (s : ℝ) (i j : V) (h : i ≠ j) :
    contrastVariance s (some i) (some j) = 2 := by
  have H := two_coord_center_variance (some i) (some j) (by simpa using h) 1 (-1)
  norm_num at H
  simpa [contrastVariance,score,sub_eq_add_neg] using H

omit [DecidableEq V] in
lemma contrastVariance_incident (s : ℝ) (i : V) :
    contrastVariance s (some i) none = s^2+1 := by
  have H := two_coord_center_variance (some i) (none : Option V) (by simp) 1 (-s)
  simpa [contrastVariance,score,sub_eq_add_neg,add_comm] using H

noncomputable def totalVariance (V : Type*) [Fintype V] (s : ℝ) : ℝ :=
  (∑ i : V, ∑ j : V, contrastVariance s (some i) (some j)) / 2 +
    ∑ i : V, contrastVariance s (some i) none

lemma totalVariance_eq (s : ℝ) : totalVariance V s = size V*(s^2+size V) := by
  have H (i j : V) : contrastVariance s (some i) (some j) = 2 - (if i=j then 2 else 0) := by
    by_cases h : i=j
    · subst j; simp [contrastVariance_self]
    · simp [h,contrastVariance_stable]
  have E (i : V) : (∑ j : V, contrastVariance s (some i) (some j)) = size V*2-2 := by
    simp only [H, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, size]
  simp only [totalVariance, E, contrastVariance_incident, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  change size V*(size V*2-2)/2+size V*(s^2+1)=_
  ring

lemma normalized_variance_stable (s : ℝ) (i j : V) (h : i ≠ j) :
    contrastVariance s (some i) (some j) / totalVariance V s = stableMass V s := by
  rw [contrastVariance_stable s i j h,totalVariance_eq]
  rfl

lemma normalized_variance_incident (s : ℝ) (i : V) :
    contrastVariance s (some i) none / totalVariance V s = incidentMass V s := by
  rw [contrastVariance_incident,totalVariance_eq,incidentMass,limitMass,div_div,mul_comm (size V)]

#print axioms totalVariance_eq

end BradleyTerryA
