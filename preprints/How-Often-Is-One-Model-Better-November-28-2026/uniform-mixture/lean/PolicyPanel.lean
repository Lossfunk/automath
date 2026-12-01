import PolicyLevels
import PolicyContinuum

noncomputable section
open scoped BigOperators
namespace UniformPolicy
open PairedDiscordance
attribute [local instance] Classical.propDecidable

variable {T : Type} [Fintype T] [Nonempty T]

abbrev PanelTrace (T : Type) (origin Δ : ℝ) (m J : ℕ) : Type :=
  Σ s : T × Option (Fin (J+1)), (vectorSeedTree s.1 origin Δ m J s.2).Leaf

def panelWeight (L : QueryLaw T SignedPair) (origin Δ : ℝ) (m J : ℕ)
    (w : PanelTrace T origin Δ m J) : ℝ :=
  (Fintype.card T:ℝ)⁻¹ * levelSeedWeight J w.1.2 *
    (vectorSeedTree w.1.1 origin Δ m J w.1.2).leafMass L w.2

def panelFunction (origin Δ : ℝ) (m J : ℕ) (w : PanelTrace T origin Δ m J) : ℝ→ℝ :=
    (vectorSeedTree w.1.1 origin Δ m J w.1.2).leafValue w.2

def panelExpense (origin Δ : ℝ) (m J : ℕ) (w : PanelTrace T origin Δ m J) : ℕ :=
    (vectorSeedTree w.1.1 origin Δ m J w.1.2).leafDepth w.2

theorem seedWeight_nonneg (J : ℕ) (q : Option (Fin (J+1))) : 0≤levelSeedWeight J q := by
  cases q with
  | some j => exact (levelWeight_pos j).le
  | none => exact sub_nonneg.mpr (levelWeights_total_le _)

theorem seedWeight_total (J : ℕ) : (∑ q,levelSeedWeight J q)=1 := by
  rw [Fintype.sum_option]
  simp [levelSeedWeight,Fin.sum_univ_eq_sum_range]

theorem panelWeight_nonneg (L : QueryLaw T SignedPair) (origin Δ : ℝ) (m J : ℕ)
    (w : PanelTrace T origin Δ m J) : 0≤panelWeight L origin Δ m J w :=
  mul_nonneg (mul_nonneg (by positivity) (seedWeight_nonneg _ _)) (Query.leafMass_nonneg _ _ _)

theorem panel_trace_eval (L : QueryLaw T SignedPair) (origin Δ : ℝ) (m J : ℕ) (F : ℕ→(ℝ→ℝ)→ℝ) :
    (∑ w,panelWeight L origin Δ m J w * F (panelExpense origin Δ m J w) (panelFunction origin Δ m J w)) =
      panelMean (fun i => ∑ j,levelSeedWeight J j *
        (vectorSeedTree i origin Δ m J j).expectDepth L F) := by
  simp only [panelWeight,panelExpense,panelFunction,Fintype.sum_sigma,Fintype.sum_prod_type,mul_assoc,
    ← Finset.mul_sum,← Query.expectDepth_leaves,panelMean,div_eq_mul_inv]
  rw [mul_comm]

theorem panelWeight_total (L : QueryLaw T SignedPair) (origin Δ : ℝ) (m J : ℕ) :
    (∑ w,panelWeight L origin Δ m J w)=1 := by
  have h := panel_trace_eval L origin Δ m J (fun _ _ => 1)
  simp only [mul_one,Query.expectDepth_ignore,expect_const,seedWeight_total,panelMean_const] at h
  exact h

def smoothedPanel (L : QueryLaw T SignedPair) (origin Δ t : ℝ) : ℝ :=
  panelMean (fun i => smoothed origin Δ (∑ o,L.mass i o*mixedObservation t o))

theorem panel_bias (L : QueryLaw T SignedPair) (origin Δ t : ℝ) (hd : 0<Δ)
    (ht0 : 0≤t) (ht1 : t≤1) (m J : ℕ) (hm : 0<m) (hscale : 1≤(m:ℝ)*Δ) :
    |(∑ w,panelWeight L origin Δ m J w*panelFunction origin Δ m J w t) -
      smoothedPanel L origin Δ t| ≤ 4/(2:ℝ)^J := by
  rw [show (∑ w,panelWeight L origin Δ m J w*panelFunction origin Δ m J w t) =
      panelMean (fun i => vectorSeedEval L i origin Δ m J (fun F => F t)) by
    simpa only [Query.expectDepth_ignore] using panel_trace_eval L origin Δ m J (fun _ F => F t)]
  simp only [vectorSeed_mean,smoothedPanel]
  let c := 4/(2:ℝ)^J
  let G (i : T) := smoothed origin Δ (∑ o,L.mass i o*mixedObservation t o)
  let H (i : T) := mixtureBias L i origin Δ m J t
  have hb (i : T) : |H i-G i|≤c := mixture_bias_bound L i origin Δ t ht0 ht1 hd m J hm hscale
  have ha := panelMean_mono H (fun i => G i+c) (fun i => by change H i≤G i+c; linarith only [(abs_le.mp (hb i)).2])
  have hl := panelMean_mono (fun i => G i+ -c) H (fun i => by change G i + -c≤H i; linarith only [(abs_le.mp (hb i)).1])
  rw [panelMean_add,panelMean_const] at ha hl
  change |panelMean H-panelMean G|≤c
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [ha]⟩

theorem panel_cost (L : QueryLaw T SignedPair) (origin Δ q : ℝ) (m J : ℕ)
    (hq : panelMean (jointDiscord L)≤q) :
    (∑ w,panelWeight L origin Δ m J w*(panelExpense origin Δ m J w:ℝ))≤
      3*(m:ℝ)+2*(m:ℝ)^2*q := by
  rw [show (∑ w,panelWeight L origin Δ m J w*(panelExpense origin Δ m J w:ℝ)) =
      panelMean (fun i => vectorSeedCost L i origin Δ m J) from
    panel_trace_eval L origin Δ m J (fun d _ => (d:ℝ))]
  refine (panelMean_mono _ _ (fun i => vectorSeed_cost_bound L i origin Δ m J)).trans ?_
  rw [panelMean_add,panelMean_const,panelMean_smul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hq (by positivity)) _

theorem panel_variation {M : ℕ} (L : QueryLaw T SignedPair) (origin Δ : ℝ) (m J : ℕ)
    (hd : 0<Δ) (hm : 0<m) (hscale : 1≤(m:ℝ)*Δ)
    (g : Fin (M+1)→ℝ) (hmon : Monotone g) (hg : ∀ j,0≤g j ∧ g j≤1) :
    (∑ w,panelWeight L origin Δ m J w*gridVarSq g (panelFunction origin Δ m J w))≤1936518 := by
  rw [show (∑ w,panelWeight L origin Δ m J w*gridVarSq g (panelFunction origin Δ m J w)) =
      panelMean (fun i => vectorSeedEval L i origin Δ m J (gridVarSq g)) by
    simpa only [Query.expectDepth_ignore] using panel_trace_eval L origin Δ m J (fun _ F => gridVarSq g F)]
  rw [← panelMean_const (T:=T) (1936518:ℝ)]
  exact panelMean_mono _ _ fun i => vectorSeed_var_bound L i origin Δ m J hd hm hscale g hmon hg

end UniformPolicy
#print axioms UniformPolicy.panel_bias
#print axioms UniformPolicy.panel_cost
#print axioms UniformPolicy.panel_variation
