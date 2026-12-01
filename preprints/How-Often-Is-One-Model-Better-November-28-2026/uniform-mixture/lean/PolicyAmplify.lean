import PolicyBlock
import Amplify

noncomputable section
open scoped BigOperators
namespace UniformPolicy
open PairedDiscordance
attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W]

omit [Fintype W] in
@[simp] theorem list_count_as_sum {k : ℕ} (bad : W→Bool) (ws : Fin k→W) :
    (List.ofFn ws).countP bad = ∑ i, if bad (ws i) then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,List.countP_cons,ih]
    cases h : bad (ws 0) <;> simp [h,Nat.add_comm]

theorem median_all {k : ℕ} (hk : 0<k) (Bad : W→Prop) (F : W→ℝ) (c s : ℝ)
    (hf : ∀ w, ¬Bad w → |F w-c| ≤ s) (ws : Fin k→W)
    (hb : s< |median (List.ofFn (fun i => F (ws i)))-c|) :
    k ≤ 2*∑ i, if Bad (ws i) then 1 else 0 := by
  have H := median_bad_count (List.ofFn (fun i => F (ws i))) c s
    (by simpa only [List.length_ofFn] using hk) (not_le_of_gt hb)
  rw [List.length_ofFn, list_count_as_sum (fun x : ℝ => decide (¬ |x-c| ≤ s)) (fun i => F (ws i))] at H
  refine H.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun i _ => ?_)))
  by_cases h : Bad (ws i)
  · simp only [h,if_true]; split <;> omega
  · simp [h,hf _ h]

theorem bad_count_tail (p : W→ℝ) (hn : ∀ w,0≤p w) (ht : (∑ w,p w)=1)
    (Bad : W→Prop) (hb : (∑ w,p w*(if Bad w then 1 else 0))≤1/4) (k : ℕ) :
    (∑ ws : Fin k→W, productMass (fun _ => p) ws *
      (if k≤2*∑ i,if Bad (ws i) then 1 else 0 then 1 else 0)) ≤ (7/8:ℝ)^k := by
  let r := ∑ w,p w*(if Bad w then 1 else 0)
  let B (w : W) := if Bad w then 1 else 0
  have hr : 0≤r := Finset.sum_nonneg (fun w _ => mul_nonneg (hn w) (by split <;> norm_num))
  have hr' : r≤1/4 := hb
  calc
    _ ≤ ∑ ws : Fin k→W,productMass (fun _ => p) ws *
          (((2:ℝ)^k)⁻¹*(4:ℝ)^(∑ i,B (ws i))) := by
      apply Finset.sum_le_sum
      intro ws _
      apply mul_le_mul_of_nonneg_left _ (productMass_nonneg _ (fun _ => hn) _)
      split
      · rename_i H
        change k≤2*∑ i,B (ws i) at H
        have HH := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) H
        rw [pow_mul,show (2:ℝ)^2=4 by norm_num] at HH
        rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
        exact HH
      · positivity
    _ = ((2:ℝ)^k)⁻¹*(1+3*r)^k := by
      have hpow (w : W) : (4:ℝ)^B w=1+3*(if Bad w then 1 else 0) := by
        by_cases h : Bad w <;> norm_num [B,h]
      have hw : (∑ w,p w*(4:ℝ)^B w)=1+3*r := by
        simp only [hpow,mul_add,mul_one,Finset.sum_add_distrib,ht]
        rw [Finset.mul_sum]
        apply congrArg (fun x : ℝ => 1+x)
        apply Finset.sum_congr rfl
        intro w _
        ring
      calc
        _ = ((2:ℝ)^k)⁻¹ *
            (∑ ws : Fin k→W, ∏ i,p (ws i)*(4:ℝ)^B (ws i)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ws _
          rw [productMass,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
          ring
        _ = _ := by rw [← Fintype.prod_sum (fun (_ : Fin k) w => p w*(4:ℝ)^B w)]; simp only [hw,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ ≤ _ := by
      rw [← inv_pow,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hr']) _

variable {T : Type} [Fintype T] [Nonempty T]

abbrev StudyTrace (T : Type) (origin Δ : ℝ) (m J N k : ℕ) :=
  Fin k → BlockTrace T origin Δ m J N

def studyMass (L : QueryLaw T SignedPair) (origin Δ : ℝ) (m J N k : ℕ) :
    StudyTrace T origin Δ m J N k→ℝ :=
  productMass (fun _ => panelBlockMass L origin Δ m J N)

def medianCurve (origin Δ : ℝ) (m J N B k : ℕ) (w : StudyTrace T origin Δ m J N k) (t : ℝ) : ℝ :=
  median (List.ofFn (fun i => reportedCurve origin Δ m J N B (w i) t))

theorem study_failure_bound (L : QueryLaw T SignedPair) (origin Δ ε q : ℝ)
    (m J N B k : ℕ) (hd : 0<Δ) (he : 0<ε) (hm : 0<m) (hN : 0<N) (hB : 0<B) (hk : 0<k)
    (hscale : 1≤(m:ℝ)*Δ)
    (hvar : 15863955456 ≤ (N:ℝ)*ε^2)
    (hcost : 8*(N:ℝ)*(3*(m:ℝ)+2*(m:ℝ)^2*q)≤(B:ℝ))
    (hbias : 4/(2:ℝ)^J≤ε/8) (hq : panelMean (jointDiscord L)≤q) :
    (∑ w,studyMass L origin Δ m J N k w *
       (if ∃ t : ℝ,(0≤t ∧ t≤1) ∧ ε/4 <
         |medianCurve origin Δ m J N B k w t-smoothedPanel L origin Δ t| then 1 else 0)) ≤ (7/8:ℝ)^k := by
  let p := panelBlockMass L origin Δ m J N
  have hpos : ∀ x,0≤p x := productMass_nonneg _ (fun _ => panelWeight_nonneg L origin Δ m J)
  have htotal : (∑ x,p x)=1 := productMass_sum _ (fun _ => panelWeight_total L origin Δ m J)
  let bad := badBlock L origin Δ m J N B (ε/4)
  apply le_trans _ (bad_count_tail p hpos htotal bad
    (block_failure_bound L origin Δ m J N B ε q hd he hm hN hB hscale hvar hcost hbias hq) k)
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (productMass_nonneg _ (fun _ => hpos) w)
  split
  · rename_i h
    obtain ⟨t,ht,hh⟩ := h
    have hF (x : BlockTrace T origin Δ m J N) (hx : ¬bad x) :
        |reportedCurve origin Δ m J N B x t-smoothedPanel L origin Δ t|≤ε/4 := by
      have hC : ¬tooExpensive origin Δ m J N B x :=
        fun h => hx ⟨t,ht,Or.inl h⟩
      rw [reportedCurve,if_neg hC]
      exact le_of_not_gt (fun he => hx ⟨t,ht,Or.inr he⟩)
    rw [if_pos (median_all hk bad (fun x => reportedCurve origin Δ m J N B x t)
      (smoothedPanel L origin Δ t) (ε/4) hF w hh)]
  · split <;> norm_num

end UniformPolicy
#print axioms UniformPolicy.study_failure_bound
