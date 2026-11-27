import Bounds

open Set
namespace MatrixSign.Supplement
noncomputable section
set_option maxHeartbeats 1800000

def err (b : Bool) (x : ℝ) : ℝ := if b then 1-x else x

lemma err_step (t x : ℝ) (b : Bool) (ht : 0 < t) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ step t x ∧ step t x ≤ 1 ∧
    err b (step t x) ≤ (65536:ℝ)^11*(err b x)^60 := by
  have h := step_bounds t x ht hx hx1
  refine ⟨h.1.1, by linarith [h.2.1], ?_⟩
  cases b
  · exact h.1.2
  · exact h.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (sub_nonneg.mpr hx1) _))

lemma iterate_step (t x : ℝ) (q : ℕ) (b : Bool) (ht : 0 < t) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (he : err b x ≤ 1/16) :
    0 ≤ (step t)^[q] x ∧ (step t)^[q] x ≤ 1 ∧
      err b ((step t)^[q] x) ≤ ((1/2:ℝ)^(60^q))/8 := by
  induction q with
  | zero => exact ⟨hx,hx1,by norm_num at he ⊢; linarith⟩
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h₀,h₁,h₂⟩ := err_step t _ b ht ih.1 ih.2.1
    refine ⟨h₀,h₁,h₂.trans ?_⟩
    have hp : 0 ≤ err b ((step t)^[q] x) := by cases b <;> simp [err,ih.1,sub_nonneg.mpr ih.2.1]
    calc
      _ ≤ (65536:ℝ)^11*(((1/2:ℝ)^(60^q))/8)^60 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp ih.2.2 _) (by positivity)
      _ ≤ _ := by
        rw [div_pow, ← pow_mul, ← pow_succ]
        have h : 0 ≤ (1/2:ℝ)^(60^(q+1)) := by positivity
        nlinarith only [h]

lemma pade_iterate_unit (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    |pade^[n] x| ≤ 1 := by
  by_cases h : 0 ≤ x
  · have hp := pade_iterate n x h (le_trans (le_abs_self x) hx)
    exact (abs_le.2 ⟨by linarith [hp.1],hp.2.1⟩)
  · have h' : 0 ≤ -x := by linarith
    have hp := pade_iterate n (-x) h' (le_trans (neg_le_abs x) hx)
    rw [pade_iterate_neg] at hp
    exact (abs_le.2 ⟨by linarith [hp.2.1],by linarith [hp.1]⟩)

def witness (t : ℝ) (m q : ℕ) (x : ℝ) : ℝ :=
    2 * (step t)^[q] ((1+padeCircuit^[m] x)/2) - 1

theorem warmup (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ m : ℕ, ∀ (q : ℕ) (x : ℝ), δ ≤ |x| → |x| ≤ 1 →
      |witness t m q x - signTarget x| ≤ (1/2:ℝ)^(60^q) := by
  have hb : 0 ≤ 1-δ^2 := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1.le)]
  have hb1 : 1-δ^2 < 1 := by nlinarith [sq_pos_of_pos hδ]
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (x := (1/8:ℝ)) (by norm_num) hb1
  have hnm₀ : ∀ n : ℕ, n ≤ 9^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      have : 0 < 9^m := by positivity
      omega
  have hsmall : (1-δ^2)^(9^m) ≤ 1/8 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (hnm₀ m)
    rw [hd,pow_add]
    exact (mul_le_of_le_one_right (pow_nonneg hb _) (pow_le_one₀ hb hb1.le)).trans hm.le
  refine ⟨m,?_⟩
  intro q x hx hx1
  have hp := (pade_uniform m hδ hx hx1).trans hsmall
  have hpunit := abs_le.1 (pade_iterate_unit m x hx1)
  let y := (1+pade^[m] x)/2
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  unfold witness
  rw [padeCircuit_eq]
  change |2*(step t)^[q] y-1-signTarget x| ≤ _
  by_cases hs : 0 ≤ x
  · rw [signTarget, if_pos hs] at hp ⊢
    have he : err true y ≤ 1/16 := by
      simp [err,y]
      linarith [(abs_le.1 hp).1]
    obtain ⟨_,hv,hb⟩ := iterate_step t y q true ht hy hy1 he
    simp only [err,if_true] at hb
    rw [abs_of_nonpos (by linarith : 2*(step t)^[q] y-1-1 ≤ 0)]
    linarith [show 0 ≤ (1/2:ℝ)^(60^q) by positivity]
  · rw [signTarget, if_neg hs] at hp ⊢
    have he : err false y ≤ 1/16 := by
      simp [err,y]
      linarith [(abs_le.1 hp).2]
    obtain ⟨hv,_,hb⟩ := iterate_step t y q false ht hy hy1 he
    simp only [err, Bool.false_eq_true, if_false] at hb
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*(step t)^[q] y-1-(-1))]
    linarith [show 0 ≤ (1/2:ℝ)^(60^q) by positivity]

def newCoefficient (δ : ℝ) : ℝ :=
    (-Real.log (1/2))/(-Real.log (spread δ 1 / 4))

theorem new_cubic_cost_lower (q : ℕ) (cs : List (ℝ × ℝ)) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (h : ∀ x ∈ Icc δ 1, |cubicRun cs x - 1| ≤ (1/2:ℝ)^(60^q)) :
    (q : ℝ)*Real.log 60 + Real.log (newCoefficient δ) ≤ (cs.length : ℝ)*Real.log 2 := by
  let a := spread δ 1 / 4
  let b : ℝ := 1/2
  have ha : 0 < a := by
    unfold a spread
    exact div_pos (div_pos (sub_pos.mpr hδ1) (by linarith)) (by norm_num)
  have ha1 : a < 1 := by dsimp [a]; linarith [spread_le_one hδ hδ1.le]
  have hb : 0 < b := by norm_num [b]
  have hb1 : b < 1 := by norm_num [b]
  have hc := cubic_run_lower cs hδ hδ1.le (fun x hx =>
    (show abs (abs (cubicRun cs x)-1) ≤ |cubicRun cs x - 1| by
      simpa using abs_abs_sub_abs_le_abs_sub (cubicRun cs x) (1:ℝ)).trans (h x hx))
  change 4*a^(2^cs.length) ≤ b^(60^q) at hc
  have hc' : a^(2^cs.length) ≤ b^(60^q) := by
    linarith [pow_nonneg ha.le (2^cs.length)]
  have hl := Real.log_le_log (pow_pos ha _) hc'
  rw [Real.log_pow,Real.log_pow] at hl
  have hla := Real.log_neg ha ha1
  have hlb := Real.log_neg hb hb1
  have hcoef : 0 < newCoefficient δ := div_pos (neg_pos.mpr hlb) (neg_pos.mpr hla)
  have hd : newCoefficient δ * (60:ℝ)^q ≤ (2:ℝ)^cs.length := by
    change (-Real.log b)/(-Real.log a) * (60:ℝ)^q ≤ (2:ℝ)^cs.length
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (neg_pos.mpr hla)).2
    push_cast at hl
    linarith
  have hlogs := Real.log_le_log (mul_pos hcoef (by positivity)) hd
  rw [Real.log_mul hcoef.ne' (by positivity),Real.log_pow,Real.log_pow] at hlogs
  linarith

theorem fixed_gap_four_product_witness {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ t ∈ Icc left right, FourCircuit (Q t) ∧ ∃ m : ℕ,
      (∀ (q : ℕ) (x : ℝ), δ ≤ |x| → |x| ≤ 1 →
        |witness t m q x - signTarget x| ≤ (1/2:ℝ)^(60^q)) ∧
      ∀ (q : ℕ) (cs : List (ℝ × ℝ)),
        (∀ x ∈ Icc δ 1, |cubicRun cs x - 1| ≤ (1/2:ℝ)^(60^q)) →
        (q : ℝ)*Real.log 60 + Real.log (newCoefficient δ) ≤ (cs.length : ℝ)*Real.log 2 := by
  obtain ⟨t, ht, hc⟩ := exists_four_product_polynomial
  have htpos : 0 < t := (show 0 < left by norm_num [left]).trans_le ht.1
  obtain ⟨m, hm⟩ := warmup t δ htpos hδ hδ1
  exact ⟨t, ht, hc, m, hm, fun q cs => new_cubic_cost_lower q cs hδ hδ1⟩

/-- Local exponent per product strictly exceeds the SP8 order-20 per six products. -/
theorem improvement_over_SP8 : 8*Real.log 20 < 6*Real.log 60 := by
  have h := Real.log_lt_log (show 0 < (20:ℝ)^8 by positivity)
    (show (20:ℝ)^8 < (60:ℝ)^6 by norm_num)
  rwa [Real.log_pow,Real.log_pow] at h

#print axioms fixed_gap_four_product_witness
#print axioms improvement_over_SP8
end
end MatrixSign.Supplement
