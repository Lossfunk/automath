import SignConcentration

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

variable {T S : Type*} [Fintype T] [DecidableEq T] [Fintype S]

theorem prob_bounds (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hn : (∑ s,w s)=1)
    (t : S → PairTree T Interval) (p : OutcomeLaw T) (e : Interval → Prop) :
    0 ≤ probability w t p e ∧ probability w t p e ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (PairTree.expect_bounds p _ (ind_bounds e) _).1
  · unfold probability
    rw [← hn]
    exact Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (hw s)
      (PairTree.expect_bounds p _ (ind_bounds e) _).2

theorem prob_mono (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (t : S → PairTree T Interval) (p : OutcomeLaw T) {e f : Interval → Prop}
    (h : ∀ r, e r → f r) :
    probability w t p e ≤ probability w t p f := by
  classical
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (hw s)
  apply PairTree.expect_mono
  intro r
  by_cases hr : e r
  · simp [ind,hr,h r hr]
  · exact (show ind e r = 0 by simp [ind,hr]) ▸ (ind_bounds f r).1

theorem prob_compl (w : S → ℝ) (hn : (∑ s,w s)=1)
    (t : S → PairTree T Interval) (p : OutcomeLaw T) (e : Interval → Prop) :
    probability w t p e+probability w t p (fun r => ¬e r) = 1 := by
  classical
  have hh (r : Interval) : ind e r+ind (fun r => ¬e r) r=1 := by
    by_cases h : e r <;> simp [ind,h]
  unfold probability
  simp only [← Finset.sum_add_distrib,← mul_add,← PairTree.expect_add,hh,PairTree.expect_const,mul_one,hn]

theorem latent_average (law : Bool → OutcomeLaw T) (a : ℝ) (w : S → ℝ)
    (t : S → PairTree T Interval) (e : Interval → Prop) :
    latentEvent w t law a e =
      ∑ σ, productBern a σ * probability w t (realized law σ) e := by
  unfold latentEvent probability
  simp only [weightOf_empty, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro s _
  ring

def intervalValid (θ ε : ℝ) (r : Interval) : Prop :=
  covers θ r ∧ bandWidth r ≤ ε

def highSide (r : Interval) : Prop := 1/2 ≤ r.1

theorem highSide_lower (law : Bool → OutcomeLaw T) (ε δ : ℝ) (he : 0 < ε)
    (he' : ε ≤ 1/16) (hd : 0 < δ) (hd' : δ ≤ 1/4) (hm : 0 < Fintype.card T)
    (hsize : 1 ≤ (Fintype.card T:ℝ)*ε^2*δ)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hn : (∑ s,w s)=1)
    (t : S → PairTree T Interval)
    (hcov : ∀ σ, 1-δ ≤ probability w t (realized law σ) (intervalValid (signFraction σ) ε)) :
    1-5*δ/4 ≤ latentEvent w t law (1/2+2*ε) highSide := by
  classical
  let a := (1/2:ℝ)+2*ε
  let bad (σ : T → Bool) := ε ≤ |signFraction σ-a|
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hb := signFraction_cheb (T:=T) a ε ha ha' he hm
  change (∑ σ : T → Bool, productBern a σ * ind bad σ) ≤ _ at hb
  have hmR : 0 < (Fintype.card T:ℝ) := Nat.cast_pos.mpr hm
  have hb' : 1/(4*(Fintype.card T:ℝ)*ε^2) ≤ δ/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hsize]
  have point (σ : T → Bool) :
      1-δ-ind bad σ ≤ probability w t (realized law σ) highSide := by
    by_cases h : bad σ
    · simp only [ind,h,if_true]
      linarith [(prob_bounds w hw hn t (realized law σ) highSide).1]
    · have hh : signFraction σ > 1/2+ε := by
        have H := (abs_lt.mp (lt_of_not_ge h)).1
        dsimp [a] at H
        linarith
      have hevent : ∀ r, intervalValid (signFraction σ) ε r → highSide r := by
        intro r hr
        have H := hr.1.2
        have H' := hr.2
        unfold bandWidth at H'
        unfold highSide
        linarith
      simpa only [ind,h,if_false,sub_zero] using
        (hcov σ).trans (prob_mono w hw t (realized law σ) hevent)
  rw [latent_average]
  have H := Finset.sum_le_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (T → Bool))) =>
    mul_le_mul_of_nonneg_left (point σ) (productBern_nonneg _ ha ha' σ))
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,productBern_total,one_mul] at H
  have hfinal := hb.trans hb'
  linarith only [H,hfinal]

theorem highSide_upper (law : Bool → OutcomeLaw T) (ε δ : ℝ) (he : 0 < ε)
    (he' : ε ≤ 1/16) (_hd : 0 < δ) (_hd' : δ ≤ 1/4) (hm : 0 < Fintype.card T)
    (hsize : 1 ≤ (Fintype.card T:ℝ)*ε^2*δ)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hn : (∑ s,w s)=1)
    (t : S → PairTree T Interval)
    (hcov : ∀ σ, 1-δ ≤ probability w t (realized law σ) (intervalValid (signFraction σ) ε)) :
    latentEvent w t law (1-(1/2+2*ε)) highSide ≤ 5*δ/4 := by
  classical
  let a := (1:ℝ)-(1/2+2*ε)
  let bad (σ : T → Bool) := ε ≤ |signFraction σ-a|
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hb := signFraction_cheb (T:=T) a ε ha ha' he hm
  change (∑ σ : T → Bool, productBern a σ * ind bad σ) ≤ _ at hb
  have hmR : 0 < (Fintype.card T:ℝ) := Nat.cast_pos.mpr hm
  have hb' : 1/(4*(Fintype.card T:ℝ)*ε^2) ≤ δ/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hsize]
  have point (σ : T → Bool) :
      probability w t (realized law σ) highSide ≤ δ+ind bad σ := by
    by_cases h : bad σ
    · simp only [ind,h,if_true]
      linarith [(prob_bounds w hw hn t (realized law σ) highSide).2]
    · have hh : signFraction σ < 1/2 := by
        have H := (abs_lt.mp (lt_of_not_ge h)).2
        dsimp [a] at H
        linarith
      have hevent : ∀ r, intervalValid (signFraction σ) ε r → ¬highSide r := by
        intro r hr hv
        have H := hr.1.1
        unfold highSide at hv
        linarith
      have H := (hcov σ).trans (prob_mono w hw t (realized law σ) hevent)
      have H' := prob_compl w hn t (realized law σ) highSide
      simp only [ind,h,if_false,add_zero]
      linarith only [H,H']
  rw [latent_average]
  have H := Finset.sum_le_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (T → Bool))) =>
    mul_le_mul_of_nonneg_left (point σ) (productBern_nonneg _ ha ha' σ))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,productBern_total,one_mul] at H
  have hfinal := hb.trans hb'
  linarith only [H,hfinal]

theorem hard_interval_budget (q τ Δ ε δ : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hτ : |τ| ≤ q/2) (hΔ : 0 < Δ) (hd : Δ ≤ q/4)
    (he : 0 < ε) (he' : ε ≤ 1/16) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hm : 0 < Fintype.card T) (hsize : 1 ≤ (Fintype.card T:ℝ)*ε^2*δ)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hn : (∑ s,w s)=1)
    (t : S → PairTree T Interval) (B : ℕ) (ht : ∀ s,(t s).Capped B)
    (hcov : ∀ σ, 1-δ ≤ probability w t
      (realized (hardPair q τ Δ hq hq1 hτ hΔ.le hd) σ) (intervalValid (signFraction σ) ε)) :
    121/(320*δ) ≤ (1+1152*ε^2*Δ^2/q)^B := by
  let law : Bool → OutcomeLaw T := hardPair q τ Δ hq hq1 hτ hΔ.le hd
  have h₁ := highSide_lower law ε δ he he' hδ hδ' hm hsize w hw hn t hcov
  have h₂ := highSide_upper law ε δ he he' hδ hδ' hm hsize w hw hn t hcov
  have H := hard_adaptive_comparison q τ Δ ε hq hq1 hτ hΔ.le hd he.le he' w hw hn t B ht highSide
  dsimp only at H
  let R := (1+1152*ε^2*Δ^2/q)^B
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have hP : 11/16 ≤ latentEvent w t law (1/2+2*ε) highSide := by linarith only [h₁,hδ']
  have hsq : (11/16:ℝ)^2 ≤ (latentEvent w t law (1/2+2*ε) highSide)^2 :=
    pow_le_pow_left₀ (by norm_num) hP 2
  have H' : (11/16:ℝ)^2 ≤ R*(5*δ/4) := hsq.trans (H.trans (mul_le_mul_of_nonneg_left h₂ hr))
  apply (div_le_iff₀ (by positivity)).mpr
  change 121 ≤ R*(320*δ)
  nlinarith only [H']

end PairedDiscordance
#print axioms PairedDiscordance.hard_interval_budget
