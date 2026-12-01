import PolicyPanel

noncomputable section
open scoped BigOperators
namespace UniformPolicy
open PairedDiscordance
attribute [local instance] Classical.propDecidable

variable {T : Type} [Fintype T] [Nonempty T]

theorem blockCenter_marginal {A : Type*} [Fintype A] {n M : ℕ}
    (p : A→ℝ) (hp : (∑ a,p a)=1) (Y : A→Grid M) (hn : 0<n) (j : Fin (M+1)) :
    blockCenter (fun _ : Fin n => p) (fun _ => Y) j = ∑ a,p a*Y a j := by
  unfold blockCenter blockSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e (i : Fin n) :
      (∑ w,productMass (fun _ : Fin n => p) w*(Y (w i) j))=∑ a,p a*Y a j :=
    productMass_marginal _ (fun _ => hp) i (fun a => Y a j)
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')

variable (L : QueryLaw T SignedPair) (origin Δ : ℝ) (m J N B : ℕ)

abbrev BlockTrace (T : Type) (origin Δ : ℝ) (m J N : ℕ) :=
  Fin N → PanelTrace T origin Δ m J

def panelBlockMass : BlockTrace T origin Δ m J N→ℝ :=
  productMass (fun _ => panelWeight L origin Δ m J)

def uncappedCurve (w : BlockTrace T origin Δ m J N) (t : ℝ) : ℝ :=
  (∑ i,panelFunction origin Δ m J (w i) t)/(N:ℝ)

def tooExpensive (w : BlockTrace T origin Δ m J N) : Prop :=
  B < blockCost (fun _ => panelExpense origin Δ m J) w

def reportedCurve (w : BlockTrace T origin Δ m J N) : ℝ→ℝ :=
  if tooExpensive origin Δ m J N B w then fun _ => 0 else uncappedCurve origin Δ m J N w

def badBlock (s : ℝ) (w : BlockTrace T origin Δ m J N) : Prop :=
  ∃ t : ℝ, (0≤t ∧ t≤1) ∧ (tooExpensive origin Δ m J N B w ∨
    s< |uncappedCurve origin Δ m J N w t-smoothedPanel L origin Δ t|)

theorem block_failure_bound (ε q : ℝ) (hd : 0<Δ) (he : 0<ε) (hm : 0<m) (hN : 0<N) (hB : 0<B)
    (hscale : 1≤(m:ℝ)*Δ)
    (hvar : 15863955456 ≤ (N:ℝ)*ε^2)
    (hcost : 8*(N:ℝ)*(3*(m:ℝ)+2*(m:ℝ)^2*q)≤(B:ℝ))
    (hbias : 4/(2:ℝ)^J≤ε/8) (hq : panelMean (jointDiscord L)≤q) :
    (∑ w,panelBlockMass L origin Δ m J N w *
       (if badBlock L origin Δ m J N B (ε/4) w then 1 else 0)) ≤ 1/4 := by
  let p := panelWeight L origin Δ m J
  let C := fun _ : Fin N => panelExpense (T:=T) origin Δ m J
  have hp : ∀ w,0≤p w := panelWeight_nonneg _ _ _ _ _
  have h1 : (∑ w,p w)=1 := panelWeight_total L origin Δ m J
  refine finite_outcomes_whole_interval _ _ _ (fun M g hmon hg => ?_)
  let Y := fun (w : PanelTrace T origin Δ m J) j => panelFunction origin Δ m J w (g j)
  let s : ℝ := ε/8
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hB' : 0<(B:ℝ) := by exact_mod_cast hB
  have hs : 0<s := by dsimp [s]; positivity
  have H := cap_grid_tail (fun _ => p) (fun _ => hp) (fun _ => h1)
    (fun _ => Y) C B s hB hs hN
  have hv' : (16*∑ _ : Fin N,∑ a,p a*(totalVariation (gridIncrements (Y a)))^2)/
        ((N:ℝ)*s)^2 ≤ 1/8 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    have hV : (∑ a,p a*(totalVariation (gridIncrements (Y a)))^2)≤1936518 :=
      panel_variation L origin Δ m J hd hm hscale g hmon hg
    have hM := mul_le_mul_of_nonneg_left hV (by positivity : 0≤16*(N:ℝ))
    have hA := mul_le_mul_of_nonneg_left hvar (by positivity : 0≤(N:ℝ))
    dsimp [s]
    nlinarith only [hM,hA]
  have hc' : costBound (fun _ => p) C/(B:ℝ)≤1/8 := by
    apply (div_le_iff₀ hB').mpr
    simp only [costBound,C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (panel_cost L origin Δ q m J hq) hN'.le
    linarith only [h,hcost]
  calc
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (productMass_nonneg _ (fun _ => hp) w)
      split
      · rename_i hbad
        obtain ⟨j,hj⟩ := hbad
        have hbad' : ¬ (cappedGrid (fun _ => Y) C B w).elim False
            (fun f => ∀ j,|f j-blockCenter (fun _ : Fin N => p) (fun _ => Y) j|≤s) := by
          intro hg'
          by_cases hC : blockCost C w≤B
          · have hCe : ¬ tooExpensive origin Δ m J N B w := not_lt_of_ge hC
            have hnear : |uncappedCurve origin Δ m J N w (g j) -
                 blockCenter (fun _ : Fin N => p) (fun _ => Y) j|≤s := by
              simp only [cappedGrid,hC,if_true,Option.elim] at hg'
              exact hg' j
            have hf : |blockCenter (fun _ : Fin N => p) (fun _ => Y) j-smoothedPanel L origin Δ (g j)|≤s := by
              rw [blockCenter_marginal p h1 Y hN]
              exact (panel_bias L origin Δ (g j) hd (hg j).1 (hg j).2 m J hm hscale).trans hbias
            have htriangle := (abs_sub_le (uncappedCurve origin Δ m J N w (g j))
              (blockCenter (fun _ : Fin N => p) (fun _ => Y) j) (smoothedPanel L origin Δ (g j))).trans (add_le_add hnear hf)
            have := hj.resolve_left hCe
            dsimp [s] at htriangle
            linarith
          · simp [cappedGrid,hC] at hg'
        rw [if_pos hbad']
      · split <;> norm_num
    _ ≤ _ := H
    _ ≤ _ := by linarith only [hv',hc']

end UniformPolicy
#print axioms UniformPolicy.block_failure_bound
