import PolicyVariance
noncomputable section
open scoped BigOperators
namespace UniformPolicy
open PairedDiscordance
theorem general_smooth_bias {A : Type*} [Fintype A] (p x0 : A→ℝ)
    (hp : (∑ o,p o)=1) (hn : ∀ o,0≤p o) (v : ℝ) (hv : (∑ o,p o*(x0 o)^2)≤v)
    (origin Δ : ℝ) (hΔ : 0 < Δ) (b : ℕ) (hb : 0 < b) :
    |PairedDiscordance.walk p x0 b (fun z => smoothed origin Δ (z/(b:ℝ))) -
      smoothed origin Δ (∑ o,p o*x0 o)| ≤ 4*v/((b:ℝ)*Δ^2) := by
  let μ := ∑ o,p o*x0 o
  let v0 := ∑ o,p o*(x0 o)^2
  have hcenter : (∑ o,p o*(x0 o-μ))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul,μ,sub_self]
  have vsum : (∑ o,p o*(x0 o-μ)^2) = v0-μ^2 := by
    have hx (o : A) : p o*(x0 o-μ)^2 =
        p o*(x0 o)^2+μ^2*p o-(2*μ)*(p o*x0 o) := by ring
    simp only [hx,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hp,v0,mul_one]
    change v0+μ^2-2*μ*μ=v0-μ^2
    ring
  let x : A → ℝ := fun o => x0 o-μ
  let s := smoothed origin Δ μ
  let d := smoothSlope origin Δ μ/(b:ℝ)
  let e := 4/((b:ℝ)^2*Δ^2)
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  rw [walk_center _ _ μ]
  have hfun (z : ℝ) : (z+(b:ℝ)*μ)/(b:ℝ)=μ+z/(b:ℝ) := by
    rw [add_div,mul_comm (b:ℝ),mul_div_cancel_right₀ _ hb'.ne',add_comm]
  simp only [hfun]
  let F (z : ℝ) := smoothed origin Δ (μ+z/(b:ℝ))
  have env (z : ℝ) : s+d*z+(-e)*z^2 ≤ F z ∧ F z ≤ s+d*z+e*z^2 := by
    have H := abs_le.mp (smooth_remainder origin Δ μ (μ+z/(b:ℝ)))
    rw [show μ+z/(b:ℝ)-μ=z/(b:ℝ) by ring] at H
    have h₁ : 4*(z/(b:ℝ)/Δ)^2=e*z^2 := by
      dsimp only [e]; rw [div_div,div_pow,mul_pow]; ring
    have h₂ : smoothSlope origin Δ μ*(z/(b:ℝ))=d*z := by
      dsimp [d]; ring
    rw [h₁,h₂] at H
    change s+d*z+(-e)*z^2 ≤ F z ∧ F z ≤ s+d*z+e*z^2
    dsimp only [F,s] at *
    exact ⟨by linarith only [H.1],by linarith only [H.2]⟩
  have hlo := PairedDiscordance.walk_le p x hn b _ _ (fun z => (env z).1)
  have hhi := PairedDiscordance.walk_le p x hn b _ _ (fun z => (env z).2)
  have M : (∑ o,p o*x o)=0 := hcenter
  have V : (∑ o,p o*(x o)^2)=v0-μ^2 := vsum
  rw [walk_affine_quadratic _ _ hp M _ V] at hlo hhi
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hs := mul_le_mul_of_nonneg_left (show v0-μ^2≤v by nlinarith only [sq_nonneg μ,hv])
    (mul_nonneg he hb'.le)
  have hform : e*((b:ℝ)*v)=4*v/((b:ℝ)*Δ^2) := by
    dsimp only [e]; field_simp [hb'.ne',hΔ.ne']; ring
  change |PairedDiscordance.walk p x b F-s| ≤ 4*v/((b:ℝ)*Δ^2)
  rw [← hform]
  exact abs_le.mpr ⟨by nlinarith only [hlo,hs],by nlinarith only [hhi,hs]⟩


variable {T : Type}

def projected (t : ℝ) (v : Totals) : ℝ := mix t v.1 v.2
def mixedObservation (t : ℝ) (o : SignedPair) : ℝ := projected t (observe o)

theorem projected_zero (t : ℝ) : projected t zeroTotals=0 := by simp [projected,zeroTotals,mix]

theorem projected_add (t : ℝ) (x y : Totals) : projected t (addTotals x y)=projected t x+projected t y := by
  dsimp [projected,addTotals,mix]; ring

theorem projected_denom (t : ℝ) (b : ℕ) (x : Totals) : denomMix b x t=projected t x/(b:ℝ) := by
  dsimp [denomMix,projected,mix]
  rw [add_div]
  ring

theorem mixedObservation_second (L : QueryLaw T SignedPair) (i : T) (t : ℝ)
    (ht0 : 0≤t) (ht1 : t≤1) :
    (∑ o,L.mass i o*(mixedObservation t o)^2)≤jointDiscord L i := by
  unfold jointDiscord
  apply Finset.sum_le_sum
  intro o _
  by_cases hz : observe o=zeroTotals
  · simp [mixedObservation,hz,projected_zero,nonzeroPair,mul_zero]
  · simp only [nonzeroPair,hz,if_false]
    have h := abs_mix t (observe o).1 (observe o).2 ht0 ht1
    have hu : |mixedObservation t o|≤1 := h.trans (max_le (endpoint_unit false o) (endpoint_unit true o))
    have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
    simp only [sq_abs,one_pow] at hh
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (L.nonneg i o)

def mixtureMeanAt (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ) (b : ℕ) (t : ℝ) : ℝ :=
  PairedDiscordance.walk (L.mass i) (mixedObservation t) b (fun z => smoothed origin Δ (z/(b:ℝ)))

def mixtureBias (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ) (m u : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m+1),bin (jointDiscord L i) m k *
    mixtureMeanAt L i origin Δ (condBatch m k*2^u) t

theorem mixtureMeanAt_batch (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ) (b : ℕ) (t : ℝ) :
    (batch i b).expect L (fun v => smoothed origin Δ (denomMix b v t)) =
      mixtureMeanAt L i origin Δ b t := by
  simp_rw [projected_denom]
  exact batch_project L i b (projected t) (projected_zero _) (projected_add t) (fun z => smoothed origin Δ (z/(b:ℝ)))

theorem vectorLevel_mean_base (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ) (m : ℕ) (t : ℝ) :
    (vectorLevel i origin Δ m 0).expect L (fun F => F t) = mixtureBias L i origin Δ m 0 t := by
  simp only [vectorLevel_expect_base,mixtureMeanAt_batch,mixtureBias,pow_zero,mul_one]

theorem mixture_antithetic_mean (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ) (b : ℕ) (t : ℝ) :
    (batch i b).expect L (fun x => (batch i b).expect L
      (fun y => UniformPolicy.correction origin Δ (denomMix b x t) (denomMix b y t))) =
      mixtureMeanAt L i origin Δ (2*b) t - mixtureMeanAt L i origin Δ b t := by
  let R := fun z : ℝ => smoothed origin Δ (z/(b:ℝ))
  let S := fun z : ℝ => smoothed origin Δ (z/(2*(b:ℝ)))
  simp_rw [projected_denom]
  have he (x y : ℝ) : UniformPolicy.correction origin Δ (x/(b:ℝ)) (y/(b:ℝ)) =
      S (x+y) + (-1/2)*(R x+R y) := by
    unfold UniformPolicy.correction S R
    rw [show (x/(b:ℝ)+y/(b:ℝ))/2=(x+y)/(2*(b:ℝ)) by ring]
    ring
  simp only [he,Query.eval_add,Query.eval_smul,expect_const]
  simp_rw [show ∀ u : ℝ, (batch i b).expect L (fun y => S (u+projected t y)) =
      PairedDiscordance.walk (L.mass i) (mixedObservation t) b (fun v => S (u+v)) from
      fun u => batch_project L i b (projected t) (projected_zero _) (projected_add t) (fun v => S (u+v))]
  rw [show (batch i b).expect L (fun x => PairedDiscordance.walk (L.mass i) (mixedObservation t) b
      (fun v => S (projected t x+v))) =
      PairedDiscordance.walk (L.mass i) (mixedObservation t) b
        (fun u => PairedDiscordance.walk (L.mass i) (mixedObservation t) b (fun v => S (u+v))) from
    batch_project L i b (projected t) (projected_zero _) (projected_add t) (fun u => PairedDiscordance.walk (L.mass i) (mixedObservation t) b (fun v => S (u+v))),
    walk_concat]
  have hsum : b+b=2*b := by omega
  rw [hsum]
  have hR : (batch i b).expect L (fun y => R (projected t y)) =
      mixtureMeanAt L i origin Δ b t := batch_project L i b (projected t) (projected_zero _) (projected_add t) R
  rw [hR]
  have hS : PairedDiscordance.walk (L.mass i) (mixedObservation t) (2*b) S =
      mixtureMeanAt L i origin Δ (2*b) t := by simp only [mixtureMeanAt,S,Nat.cast_mul,Nat.cast_ofNat]
  rw [hS]
  ring

theorem vectorLevel_mean_succ (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ) (m u : ℕ) (t : ℝ) :
    (vectorLevel i origin Δ m (u+1)).expect L (fun F => F t) =
      mixtureBias L i origin Δ m (u+1) t - mixtureBias L i origin Δ m u t := by
  simp only [vectorLevel_expect_succ,mixture_antithetic_mean,mixtureBias,← Finset.sum_sub_distrib,← mul_sub]
  apply Finset.sum_congr rfl
  intro k _
  congr 3
  rw [pow_succ]
  ring

theorem mixture_bias_bound (L : QueryLaw T SignedPair) (i : T) (origin Δ t : ℝ)
    (ht : 0≤t) (ht' : t≤1) (hd : 0<Δ) (m J : ℕ) (hm : 0<m) (hscale : 1≤(m:ℝ)*Δ) :
    |mixtureBias L i origin Δ m J t -
      smoothed origin Δ (∑ o,L.mass i o*mixedObservation t o)| ≤ 4/(2:ℝ)^J := by
  let v := jointDiscord L i
  let g := smoothed origin Δ (∑ o,L.mass i o*mixedObservation t o)
  let c := 4/(2:ℝ)^J
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hv := jointDiscord_bounds L i
  have H := (batch_inverse_bounds v Δ hv.1 hv.2 hd m hm hscale).1
  have hh (k : ℕ) :
      |mixtureMeanAt L i origin Δ (condBatch m k*2^J) t-g| ≤ c*inverseScale v Δ m k := by
    have hb : 0 < condBatch m k*2^J := by unfold condBatch; positivity
    have h := general_smooth_bias (L.mass i) (mixedObservation t) (L.total i) (L.nonneg i)
      v (mixedObservation_second L i t ht ht') origin Δ hd _ hb
    change _ ≤ 4*v/(((condBatch m k*2^J:ℕ):ℝ)*Δ^2) at h
    rw [show 4*v/(((condBatch m k*2^J:ℕ):ℝ)*Δ^2)=c*inverseScale v Δ m k by
      simp only [c,inverseScale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,mul_inv]
      change _ = 4 * (2 ^ J)⁻¹ * (v * ((condBatch m k:ℝ)⁻¹ * (Δ ^ 2)⁻¹))
      ring] at h
    exact h
  have hsum : (∑ k ∈ Finset.range (m+1),bin v m k *
      mixtureMeanAt L i origin Δ (condBatch m k*2^J) t)-g =
      ∑ k ∈ Finset.range (m+1),bin v m k*(mixtureMeanAt L i origin Δ (condBatch m k*2^J) t-g) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,bin_total,one_mul]
  change |(∑ k ∈ Finset.range (m+1),bin v m k * mixtureMeanAt L i origin Δ (condBatch m k*2^J) t)-g| ≤ c
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1),bin v m k*(c*inverseScale v Δ m k) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (bin_nonneg v hv.1 hv.2 m k)]
      exact mul_le_mul_of_nonneg_left (hh k) (bin_nonneg v hv.1 hv.2 m k)
    _ = c*(∑ k ∈ Finset.range (m+1),bin v m k*inverseScale v Δ m k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ c := mul_le_of_le_one_right hc H

end UniformPolicy
#print axioms UniformPolicy.vectorLevel_mean_succ
#print axioms UniformPolicy.mixture_bias_bound
