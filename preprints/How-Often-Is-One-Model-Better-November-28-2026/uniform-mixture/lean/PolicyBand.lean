import PolicyAmplify
import PolicyRun

noncomputable section
open scoped BigOperators
namespace UniformPolicy
open PairedDiscordance
attribute [local instance] Classical.propDecidable
variable {T : Type} [Fintype T] [Nonempty T]

def profileMean (L : QueryLaw T SignedPair) (t : ℝ) (i : T) : ℝ :=
  ∑ o,L.mass i o*mixedObservation t o

def targetProfile (L : QueryLaw T SignedPair) (τ t : ℝ) : ℝ :=
  panelMean (fun i => if τ<profileMean L t i then 1 else 0)

def thresholdBand (L : QueryLaw T SignedPair) (τ Δ t : ℝ) : ℝ :=
  panelMean (fun i => if |profileMean L t i-τ|≤Δ then 1 else 0)

theorem actual_brackets (L : QueryLaw T SignedPair) (τ Δ t : ℝ) (hd : 0<Δ) :
    smoothedPanel L τ Δ t ≤ targetProfile L τ t ∧
    targetProfile L τ t ≤ smoothedPanel L (τ-Δ) Δ t ∧
    smoothedPanel L (τ-Δ) Δ t - smoothedPanel L τ Δ t ≤ thresholdBand L τ Δ t := by
  refine ⟨panelMean_mono _ _ (fun i => (envelopes τ Δ (profileMean L t i) hd).1),
    panelMean_mono _ _ (fun i => (envelopes τ Δ (profileMean L t i) hd).2.1),?_⟩
  let F (i : T) := smoothed (τ-Δ) Δ (profileMean L t i)
  let G (i : T) := smoothed τ Δ (profileMean L t i)
  have h := panelMean_mono (fun i => F i + (-1:ℝ)*G i)
    (fun i => if |profileMean L t i-τ|≤Δ then 1 else 0) (fun i => by
      have hh := (envelopes τ Δ (profileMean L t i) hd).2.2.2
      change F i-G i≤_ at hh
      change F i+(-1:ℝ)*G i ≤ _
      linarith only [hh])
  rw [panelMean_add,panelMean_smul] at h
  change panelMean F - panelMean G ≤ _
  change _≤thresholdBand L τ Δ t at h
  linarith only [h]

def confidenceInterval (ε a b : ℝ) : ℝ×ℝ :=
  if a-ε/4≤b+ε/4 then (a-ε/4,b+ε/4) else (0,1)

theorem valid_interval (L : QueryLaw T SignedPair) (τ Δ ε t a b : ℝ) (hd : 0<Δ)
    (ha : |a-smoothedPanel L τ Δ t|≤ε/4)
    (hb : |b-smoothedPanel L (τ-Δ) Δ t|≤ε/4) :
    let C := confidenceInterval ε a b
    C.1≤targetProfile L τ t ∧ targetProfile L τ t≤C.2 ∧ C.2-C.1≤thresholdBand L τ Δ t+ε := by
  have h := actual_brackets L τ Δ t hd
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have h3 : a-ε/4≤b+ε/4 := by linarith only [h.1,h.2.1,h1.2,h2.1]
  simp only [confidenceInterval,h3,if_true]
  exact ⟨by linarith only [h.1,h1.2],by linarith only [h.2.1,h2.1],by linarith only [h.2.2,h1.1,h2.2]⟩

theorem studyMass_nonneg (L : QueryLaw T SignedPair) (o Δ : ℝ) (m J N k : ℕ)
    (w : StudyTrace T o Δ m J N k) : 0≤studyMass L o Δ m J N k w :=
  productMass_nonneg _ (fun _ => productMass_nonneg _ (fun _ => panelWeight_nonneg L o Δ m J)) w

theorem studyMass_total (L : QueryLaw T SignedPair) (o Δ : ℝ) (m J N k : ℕ) :
    (∑ w,studyMass L o Δ m J N k w)=1 :=
  productMass_sum _ (fun _ => productMass_sum _ (fun _ => panelWeight_total L o Δ m J))

theorem finite_panel_uniform_band (L : QueryLaw T SignedPair) (τ Δ ε q : ℝ)
    (m J N B k : ℕ) (hd : 0<Δ) (he : 0<ε) (hm : 0<m) (hN : 0<N) (hB : 0<B) (hk : 0<k)
    (hscale : 1≤(m:ℝ)*Δ)
    (hvar : 15863955456 ≤ (N:ℝ)*ε^2)
    (hcost : 8*(N:ℝ)*(3*(m:ℝ)+2*(m:ℝ)^2*q)≤(B:ℝ))
    (hbias : 4/(2:ℝ)^J≤ε/8) (hq : panelMean (jointDiscord L)≤q) :
    let P := studyMass L τ Δ m J N k
    let Q := studyMass L (τ-Δ) Δ m J N k
    (∑ w : StudyTrace T τ Δ m J N k × StudyTrace T (τ-Δ) Δ m J N k,
      P w.1*Q w.2*(if ∃ t : ℝ, (0≤t ∧ t≤1) ∧
        let I := confidenceInterval ε (medianCurve τ Δ m J N B k w.1 t)
          (medianCurve (τ-Δ) Δ m J N B k w.2 t)
        ¬(I.1≤targetProfile L τ t ∧ targetProfile L τ t≤I.2 ∧ I.2-I.1≤thresholdBand L τ Δ t+ε)
        then 1 else 0)) ≤ 2*(7/8:ℝ)^k := by
  dsimp only
  let P := studyMass L τ Δ m J N k
  let Q := studyMass L (τ-Δ) Δ m J N k
  let badP (w : StudyTrace T τ Δ m J N k) := ∃ t : ℝ, (0≤t ∧ t≤1) ∧
    ε/4 < |medianCurve τ Δ m J N B k w t-smoothedPanel L τ Δ t|
  let badQ (w : StudyTrace T (τ-Δ) Δ m J N k) := ∃ t : ℝ, (0≤t ∧ t≤1) ∧
    ε/4 < |medianCurve (τ-Δ) Δ m J N B k w t-smoothedPanel L (τ-Δ) Δ t|
  let A (w : StudyTrace T τ Δ m J N k) : ℝ := if badP w then 1 else 0
  let D (w : StudyTrace T (τ-Δ) Δ m J N k) : ℝ := if badQ w then 1 else 0
  have hP := study_failure_bound L τ Δ ε q m J N B k hd he hm hN hB hk hscale hvar hcost hbias hq
  have hQ := study_failure_bound L (τ-Δ) Δ ε q m J N B k hd he hm hN hB hk hscale hvar hcost hbias hq
  calc
    _ ≤ ∑ w : StudyTrace T τ Δ m J N k × StudyTrace T (τ-Δ) Δ m J N k,
        P w.1*Q w.2*(A w.1+D w.2) := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (studyMass_nonneg _ _ _ _ _ _ _ _) (studyMass_nonneg _ _ _ _ _ _ _ _))
      split
      · rename_i hbad
        obtain ⟨t,ht,htbad⟩ := hbad
        by_cases hA : badP w.1
        · simp only [A,hA,if_true,D]
          split <;> norm_num
        by_cases hD : badQ w.2
        · simp [A,D,hA,hD]
        exact (htbad (valid_interval L τ Δ ε t _ _ hd
          (le_of_not_gt (fun hf => hA ⟨t,ht,hf⟩)) (le_of_not_gt (fun hf => hD ⟨t,ht,hf⟩)))).elim
      · unfold A D
        split <;> split <;> norm_num
    _ = (∑ w,P w*A w)+(∑ w,Q w*D w) := by
      rw [Fintype.sum_prod_type]
      have e (a b c d : ℝ) : a*b*(c+d)=(a*c)*b+a*(b*d) := by ring
      simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
        show (∑ w,P w)=1 from studyMass_total _ _ _ _ _ _ _,
        show (∑ w,Q w)=1 from studyMass_total _ _ _ _ _ _ _,mul_one,one_mul]
    _ ≤ _ := by linarith only [show (∑ w,P w*A w)≤(7/8:ℝ)^k from hP,
      show (∑ w,Q w*D w)≤(7/8:ℝ)^k from hQ]

end UniformPolicy
#print axioms UniformPolicy.finite_panel_uniform_band
