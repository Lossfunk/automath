import OccurrenceLaw

namespace FractionalSplits.Randomized
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

def mix (w x y : ℝ) := w*x+(1-w)*y

lemma mix_error {w a l r l' r' : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hl : |l'-l| ≤ a) (hr : |r'-r| ≤ a) :
    |mix w l' r'-mix w l r| ≤ a := by
  rw [show mix w l' r'-mix w l r = w*(l'-l)+(1-w)*(r'-r) by unfold mix; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (sub_nonneg.mpr hw1)]
  calc
    _ ≤ w*a+(1-w)*a := by gcongr <;> linarith
    _ = a := by ring

def argmin2 (v : Bool → ℝ) : Bool :=
  if v false ≤ v true then false else true

lemma argmin2_le (v : Bool → ℝ) (c : Bool) : v (argmin2 v) ≤ v c := by
  unfold argmin2
  split <;> rename_i h <;> cases c <;> simp_all [le_of_not_ge]

theorem two_cut_failure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a : ℝ} (weight : Bool → ℝ)
    (hw0 : ∀ c, 0 ≤ weight c) (hw1 : ∀ c, weight c ≤ 1)
    (L : Bool → Bool → ℝ) (E : Bool → Bool → Ω → ℝ)
    (hE : ∀ c b, μ {ω | a ≤ |E c b ω - L c b|} ≤ 1 / 12) :
    let trueLoss := fun c => mix (weight c) (L c false) (L c true)
    let approx := fun ω c => mix (weight c) (E c false ω) (E c true ω)
    μ {ω | ∃ c, trueLoss c + 2*a < trueLoss (argmin2 (approx ω))} ≤ 1/3 := by
  dsimp
  let bad := fun c b => {ω | a ≤ |E c b ω-L c b|}
  have hub (c b : Bool) : μ (bad c b) ≤ 1/12 := hE c b
  have hsub : {ω | ∃ c, mix (weight c) (L c false) (L c true) + 2*a <
      (fun c => mix (weight c) (L c false) (L c true))
      (argmin2 fun c => mix (weight c) (E c false ω) (E c true ω))} ⊆
      (bad false false ∪ bad false true) ∪ (bad true false ∪ bad true true) := by
    intro ω hω
    by_contra hn
    have hgood (c b : Bool) : |E c b ω - L c b| ≤ a := by
      simp only [Set.mem_union, not_or] at hn
      have hnot : ω ∉ bad c b := by
        cases c <;> cases b
        · exact hn.1.1
        · exact hn.1.2
        · exact hn.2.1
        · exact hn.2.2
      exact (lt_of_not_ge hnot).le
    let v : Bool → ℝ := fun c => mix (weight c) (E c false ω) (E c true ω)
    let t : Bool → ℝ := fun c => mix (weight c) (L c false) (L c true)
    have he (c : Bool) : |v c - t c| ≤ a :=
      mix_error (hw0 c) (hw1 c) (hgood c false) (hgood c true)
    obtain ⟨c,hc⟩ := hω
    change t c + 2*a < t (argmin2 v) at hc
    have hx := (abs_le.mp (he (argmin2 v))).1
    have hy := (abs_le.mp (he c)).2
    linarith only [hc,hx,hy,argmin2_le v c]
  calc
    _ ≤ μ ((bad false false ∪ bad false true) ∪ (bad true false ∪ bad true true)) :=
      measure_mono hsub
    _ ≤ (μ (bad false false) + μ (bad false true)) +
        (μ (bad true false) + μ (bad true true)) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ ≤ ((1:ℝ≥0∞)/12+1/12)+(1/12+1/12) :=
      add_le_add (add_le_add (hub _ _) (hub _ _)) (add_le_add (hub _ _) (hub _ _))
    _ = _ := by
      have h12 : (1:ℝ≥0∞)/12 = ENNReal.ofReal ((1:ℝ)/12) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      have h3 : (1:ℝ≥0∞)/3 = ENNReal.ofReal ((1:ℝ)/3) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [h12,h3]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num

#print axioms two_cut_failure
end
end FractionalSplits.Randomized
