import BayesHistory

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

variable {T Y : Type*} [Fintype T] [DecidableEq T]

def hardPair (q τ Δ : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hτ : |τ| ≤ q/2)
    (hΔ : 0 ≤ Δ) (hd : Δ ≤ q/4) (s : Bool) : OutcomeLaw T where
  mass _ o := cell q (mixtureMean τ Δ (if s then 1 else 0)) o
  total _ := cell_total _ _
  nonneg _ o := cell_nonneg _ _ ((mixtureMean_bound q τ Δ _ hq.le hτ hΔ hd
    (by cases s <;> constructor <;> norm_num)).trans (by linarith)) hq1 o

theorem cell_blend (q τ Δ u : ℝ) (o : Outcome) :
    u*cell q (mixtureMean τ Δ 1) o + (1-u)*cell q (mixtureMean τ Δ 0) o =
      cell q (mixtureMean τ Δ u) o := by
  unfold cell mixtureMean
  split_ifs <;> ring

theorem hard_predictives (q τ Δ : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hτ : |τ| ≤ q/2)
    (hΔ : 0 ≤ Δ) (hd : Δ ≤ q/4) (a : ℝ) (ha : 0 < a) (ha' : a < 1)
    (h : PairHistory T) (i : T) (o : Outcome) :
    let L : Bool → OutcomeLaw T := hardPair q τ Δ hq hq1 hτ hΔ hd
    (predict L a ha ha' h).mass i o =
      cell q (mixtureMean τ Δ (posterior a (localLike L i true h) (localLike L i false h))) o := by
  let L : Bool → OutcomeLaw T := hardPair q τ Δ hq hq1 hτ hΔ hd
  let u := posterior a (localLike L i true h) (localLike L i false h)
  exact cell_blend q τ Δ u o

theorem evidence_empty (law : Bool → OutcomeLaw T) (a : ℝ) :
    evidence law a [] = 1 := by
  have he (i : T) : denom law a [] i = 1 := by
    rw [denom_eq]; simp [localLike]
  simp [evidence,he]

/-- Product Bernoulli mixture over hidden signs and a common independent seed. -/
def latentEvent {S : Type*} [Fintype S] (w : S → ℝ) (t : S → PairTree T Y)
    (law : Bool → OutcomeLaw T) (a : ℝ) (E : Y → Prop) :=
  ∑ s, w s * ∑ σ, weightOf law a [] σ * (t s).expect (realized law σ) (ind E)

theorem hard_adaptive_comparison {S : Type*} [Fintype S]
    (q τ Δ ε : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hτ : |τ| ≤ q/2)
    (hΔ : 0 ≤ Δ) (hd : Δ ≤ q/4) (hε : 0 ≤ ε) (he : ε ≤ 1/16)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hwn : (∑ s,w s)=1)
    (t : S → PairTree T Y) (B : ℕ) (ht : ∀ s, (t s).Capped B) (E : Y → Prop) :
    let L : Bool → OutcomeLaw T := hardPair q τ Δ hq hq1 hτ hΔ hd
    let a := (1/2:ℝ)+2*ε
    (latentEvent w t L a E)^2 ≤ (1+1152*ε^2*Δ^2/q)^B * latentEvent w t L (1-a) E := by
  let L : Bool → OutcomeLaw T := hardPair q τ Δ hq hq1 hτ hΔ hd
  let a := (1/2:ℝ)+2*ε
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : a < 1 := by dsimp [a]; linarith
  have hc : 0 < 1-a := sub_pos.mpr hb
  have hE (v : ℝ) (h₀ : 0 < v) (h₁ : v < 1) :
      latentEvent w t L v E = ∑ s, w s * (t s).pathExpect (predict L v h₀ h₁) (ind E) [] := by
    simp only [latentEvent, latent_equals_predictive L v h₀ h₁,evidence_empty,one_mul]
  change (latentEvent w t L a E)^2 ≤ _ * latentEvent w t L (1-a) E
  rw [hE a ha hb,hE (1-a) hc (sub_lt_self _ ha)]
  apply adaptive_seed_comparison w hw hwn t B ht _ _ _ (by
    have h : (0:ℝ) ≤ 1152*ε^2*Δ^2/q := by positivity
    linarith) _ _ E
  · intro h i o
    simp only [L, hard_predictives]
    exact (predictive_ratio q τ Δ ε _ _ hq hτ hΔ hd hε he
      (localLike_nonneg L i true h) (localLike_nonneg L i false h)).1 o
  · intro h i
    simp only [L,hard_predictives]
    exact (predictive_ratio q τ Δ ε _ _ hq hτ hΔ hd hε he
      (localLike_nonneg L i true h) (localLike_nonneg L i false h)).2

end PairedDiscordance
#print axioms PairedDiscordance.hard_adaptive_comparison
