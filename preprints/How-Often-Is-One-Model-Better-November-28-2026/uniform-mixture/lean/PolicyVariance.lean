import PolicyWalk

noncomputable section
open scoped BigOperators
namespace UniformPolicy
open PairedDiscordance
variable {T : Type} {M : ℕ}

def endpoint (a : Bool) (z : Totals) : ℝ := if a then z.2 else z.1

theorem endpoint_add (a : Bool) (x y : Totals) :
    endpoint a (addTotals x y) = endpoint a x + endpoint a y := by cases a <;> rfl

theorem endpoint_unit (a : Bool) (o : SignedPair) : |endpoint a (observe o)| ≤ 1 := by
  have h (z : Fin 4) : |signOutcome z| ≤ 1 := by
    unfold signOutcome
    split_ifs <;> norm_num
  cases a <;> exact h _

theorem endpoint_variance (L : QueryLaw T SignedPair) (a : Bool) (i : T) :
    (∑ o,L.mass i o*(endpoint a (observe o))^2)≤jointDiscord L i := by
  unfold jointDiscord
  apply Finset.sum_le_sum
  intro o _
  by_cases hz : observe o=zeroTotals
  · have he : endpoint a (observe o)=0 := by rw [hz]; cases a <;> rfl
    rw [he]
    simp [nonzeroPair,hz]
  · simp only [nonzeroPair,hz,if_false]
    have h := pow_le_pow_left₀ (abs_nonneg _) (endpoint_unit a o) 2
    simp only [sq_abs,one_pow] at h
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (L.nonneg i o)

namespace Query
variable {O Y : Type} [Fintype O]

theorem eval_le (L : QueryLaw T O) (q : Query T O Y) (f g : Y→ℝ) (h : ∀ x,f x≤g x) :
    q.expect L f ≤ q.expect L g := by
  induction q with
  | pure y => exact h y
  | ask i k ih =>
    exact Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (ih o) (L.nonneg i o))

theorem eval_add (L : QueryLaw T O) (q : Query T O Y) (f g : Y→ℝ) :
    q.expect L (fun x => f x+g x) = q.expect L f+q.expect L g := by
  induction q with
  | pure y => rfl
  | ask i k ih => simp only [expect,ih,mul_add,Finset.sum_add_distrib]

theorem eval_smul (L : QueryLaw T O) (q : Query T O Y) (f : Y→ℝ) (r : ℝ) :
    q.expect L (fun x => r*f x)=r*q.expect L f := by
  induction q with
  | pure y => rfl
  | ask i k ih =>
    simp only [expect,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring

end Query

theorem batch_endpoint_fourth (L : QueryLaw T SignedPair) (a : Bool) (i : T) (b : ℕ) (Δ : ℝ) :
    (batch i b).expect L (fun x => (batch i b).expect L (fun y =>
      ((endpoint a x/(b:ℝ)-endpoint a y/(b:ℝ))/Δ)^4)) ≤
      (12*(b:ℝ)^2*(jointDiscord L i)^2+8*(b:ℝ)*jointDiscord L i)/((b:ℝ)^4*Δ^4) := by
  let π := endpoint a
  have p0 : π zeroTotals=0 := by cases a <;> rfl
  have e (x y : ℝ) : ((x/(b:ℝ)-y/(b:ℝ))/Δ)^4 =
      (((b:ℝ)^4*Δ^4))⁻¹*(x-y)^4 := by rw [← sub_div,div_div,div_pow,mul_pow,div_eq_mul_inv,mul_comm]
  simp only [e,Query.eval_smul]
  generalize hK : (((b:ℝ)^4*Δ^4))⁻¹ = K
  have hK0 : 0≤K := by rw [← hK]; positivity
  have ee : (fun x : Totals => (batch i b).expect L (fun y => (endpoint a x-endpoint a y)^4)) =
      (fun x => (fun u => (batch i b).expect L (fun y => (u-π y)^4)) (π x)) := rfl
  rw [ee, batch_project L i b π p0 (endpoint_add a) (fun u => (batch i b).expect L (fun y => (u-π y)^4))]
  simp_rw [show ∀ u : ℝ, (batch i b).expect L (fun y => (u-π y)^4) =
      PairedDiscordance.walk (L.mass i) (π ∘ observe) b (fun v => (u-v)^4) from
      fun u => batch_project L i b π p0 (endpoint_add a) (fun v => (u-v)^4)]
  rw [walk_two_diff (L.mass i) (π ∘ observe) b (fun z => z^4)]
  rw [← hK]
  simpa only [div_eq_mul_inv,mul_comm, ← hK] using mul_le_mul_of_nonneg_left
    (difference_walk_fourth_bound (L.mass i) (π ∘ observe) (L.total i) (L.nonneg i)
      (endpoint_unit a) (jointDiscord L i) (endpoint_variance L a i) b) hK0

theorem weighted_pilot_fourth (v Δ : ℝ) (hv : 0≤v) (hv' : v≤1) (hd : 0<Δ)
    (m u : ℕ) (hm : 0<m) (hscale : 1≤(m:ℝ)*Δ) :
    (∑ k ∈ Finset.range (m+1), bin v m k *
      let b := condBatch m k*2^u
      (12*(b:ℝ)^2*v^2+8*(b:ℝ)*v)/((b:ℝ)^4*Δ^4)) ≤ 32/(4:ℝ)^u := by
  have H := batch_inverse_bounds v Δ hv hv' hd m hm hscale
  apply le_trans (Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (m+1)) =>
    mul_le_mul_of_nonneg_left (pilot_level_scale v Δ hv hd m k u hm hscale) (bin_nonneg v hv hv' m k)))
  simp only [← mul_div_assoc,← Finset.sum_div]
  have h (k : ℕ) :
      bin v m k*(12*(inverseScale v Δ m k)^2+8*inverseScale v Δ m k) =
      12*(bin v m k*(inverseScale v Δ m k)^2)+8*(bin v m k*inverseScale v Δ m k) := by ring
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [H.1,H.2]

def gridVarSq (g : Fin (M+1)→ℝ) (F : ℝ→ℝ) : ℝ :=
  (totalVariation (gridIncrements (fun j => F (g j))))^2

theorem vectorLevel_base_variance (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ)
    (m : ℕ) (hd : 0<Δ) (g : Fin (M+1)→ℝ) (hm : Monotone g) :
    (vectorLevel i origin Δ m 0).expect L (gridVarSq g) ≤ 4 := by
  rw [vectorLevel_expect_base]
  have hv := jointDiscord_bounds L i
  have hh (k : ℕ) : (batch i (condBatch m k)).expect L
      (fun x => gridVarSq g (fun t => smoothed origin Δ (denomMix (condBatch m k) x t))) ≤ 4 := by
    refine (Query.eval_le L _ _ (fun _ => 4) ?_).trans_eq (expect_const L _ _)
    intro x
    have hs := base_grid_variation g hm origin Δ (x.1/(condBatch m k:ℝ)) (x.2/(condBatch m k:ℝ)) hd
    exact (pow_le_pow_left₀ (totalVariation_nonneg _) hs 2).trans_eq (by norm_num)
  refine (Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (m+1)) =>
    mul_le_mul_of_nonneg_left (hh k) (bin_nonneg _ hv.1 hv.2 _ _))).trans_eq ?_
  rw [← Finset.sum_mul,bin_total,one_mul]

theorem vectorLevel_correction_variance (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ)
    (m u : ℕ) (hd : 0<Δ) (hm : 0<m) (hscale : 1≤(m:ℝ)*Δ)
    (g : Fin (M+1)→ℝ) (hmon : Monotone g) (hg : ∀ j,0≤g j ∧ g j≤1) :
    (vectorLevel i origin Δ m (u+1)).expect L (gridVarSq g) ≤ 1681*64/(4:ℝ)^u := by
  rw [vectorLevel_expect_succ]
  let v := jointDiscord L i
  have hv := jointDiscord_bounds L i
  let Q (b : ℕ) := (12*(b:ℝ)^2*v^2+8*(b:ℝ)*v)/((b:ℝ)^4*Δ^4)
  have hlocal (b : ℕ) :
      (batch i b).expect L (fun x => (batch i b).expect L (fun y =>
        gridVarSq g (fun t => UniformPolicy.correction origin Δ (denomMix b x t) (denomMix b y t)))) ≤
       1681*(Q b+Q b) := by
    calc
      _ ≤ (batch i b).expect L (fun x => (batch i b).expect L (fun y =>
         1681*(((endpoint false x/(b:ℝ)-endpoint false y/(b:ℝ))/Δ)^4+
           ((endpoint true x/(b:ℝ)-endpoint true y/(b:ℝ))/Δ)^4))) := by
        apply Query.eval_le
        intro x
        apply Query.eval_le
        intro y
        exact squared_correction_grid_variation g hmon hg origin Δ (x.1/(b:ℝ)) (x.2/(b:ℝ)) (y.1/(b:ℝ)) (y.2/(b:ℝ))
      _ ≤ _ := by
        simp only [Query.eval_smul,Query.eval_add]
        exact mul_le_mul_of_nonneg_left (add_le_add (batch_endpoint_fourth L false i b Δ)
            (batch_endpoint_fourth L true i b Δ)) (by norm_num)
  refine (Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (m+1)) =>
    mul_le_mul_of_nonneg_left (hlocal (condBatch m k*2^u))
      (bin_nonneg v hv.1 hv.2 m k))).trans ?_
  have he (k : ℕ) : bin v m k*(1681*(Q (condBatch m k*2^u)+Q (condBatch m k*2^u))) =
      (1681*2)*(bin v m k*Q (condBatch m k*2^u)) := by ring
  simp only [he,← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (weighted_pilot_fourth v Δ hv.1 hv.2 hd m u hm hscale)
    (show 0≤(1681*2:ℝ) by norm_num)
  convert h using 1 <;> ring

end UniformPolicy
#print axioms UniformPolicy.vectorLevel_correction_variance
