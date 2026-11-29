import Gain

namespace FractionalSplits
open Real
open scoped BigOperators

lemma short_pow {δ α : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    δ^α ≤ δ^(min α (1-α)) :=
  Real.rpow_le_rpow_of_exponent_ge' hδ hδ' (le_min hα (sub_nonneg.mpr hα')) (min_le_left _ _)

lemma log_term_bound {δ α : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hα : 0 < α) : δ * (log (1/δ))^α ≤ δ^(min α (1-α)) := by
  have hlog : 0 ≤ log (1/δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδ'))
  have hu : 0 < 1/δ := one_div_pos.mpr hδ
  have hl := (Real.log_le_sub_one_of_pos hu).trans (by linarith : 1/δ - 1 ≤ 1/δ)
  have hpow := Real.rpow_le_rpow hlog hl hα.le
  calc
    _ ≤ δ * (1/δ)^α := mul_le_mul_of_nonneg_left hpow hδ.le
    _ = δ^(1-α) := by
      rw [one_div,Real.inv_rpow hδ.le,Real.rpow_sub hδ,Real.rpow_one]
      rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ' (min_le_right _ _)

lemma change_weight {α a w v : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (ha : 0 ≤ a) (haw : a ≤ w) (hwv : w ≤ v) (hv : v ≤ 1) :
    0 ≤ leaf α v a - leaf α w a ∧
    leaf α v a - leaf α w a ≤ (v-w)^(min α (1-α)) := by
  by_cases hza : a = 0
  · simp [leaf,hza, Real.rpow_nonneg (sub_nonneg.mpr hwv)]
  have ha0 := lt_of_le_of_ne ha (Ne.symm hza)
  have hw0 := ha0.trans_le haw
  have hv0 := hw0.trans_le hwv
  let s := log (w/a)
  let t := log (v/w)
  have hs : 0 ≤ s := Real.log_nonneg ((le_div_iff₀ ha0).mpr (by simpa using haw))
  have ht : 0 ≤ t := Real.log_nonneg ((le_div_iff₀ hw0).mpr (by simpa using hwv))
  have he : log (v/a) = s+t := by
    dsimp [s,t]
    simp only [Real.log_div hv0.ne' ha0.ne',Real.log_div hw0.ne' ha0.ne',
      Real.log_div hv0.ne' hw0.ne']
    ring
  unfold leaf
  rw [he]
  change 0 ≤ a * (s+t)^α - a * s^α ∧ a * (s+t)^α - a * s^α ≤ _
  refine ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hs (by linarith) hα.le) ha), ?_⟩
  have ht' : t ≤ (v-w)/w := by
    have hl := Real.log_le_sub_one_of_pos (div_pos hv0 hw0)
    rw [sub_div,div_self hw0.ne']
    exact hl
  have hb := Real.rpow_add_le_add_rpow hs ht hα.le hα'
  have hδ : 0 ≤ v-w := sub_nonneg.mpr hwv
  have qw : a * ((v-w)/w)^α ≤ (v-w)^α := by
    rw [Real.div_rpow hδ hw0.le]
    have hw1 : w ≤ 1 := hwv.trans hv
    have hm := Real.self_le_rpow_of_le_one hw0.le hw1 hα'
    have hpos := Real.rpow_pos_of_pos hw0 α
    have hd := (div_le_one hpos).mpr (haw.trans hm)
    have heq : a * ((v-w)^α / w^α) = (a / w^α) * (v-w)^α := by ring
    rw [heq]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hδ _) hd
  have haux := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht ht' hα.le) ha
  have fin := (haux.trans qw).trans (short_pow hδ (by linarith) hα.le hα')
  nlinarith only [mul_le_mul_of_nonneg_left hb ha,fin]

lemma change_joint {α a b w : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a) (haw : a ≤ w) (hw : w ≤ 1) :
    |leaf α w a - leaf α w b| ≤ 2*(a-b)^(min α (1-α)) := by
  have ha : 0 ≤ a := hb.trans hba
  have hδ : 0 ≤ a-b := sub_nonneg.mpr hba
  have hδ' : a-b ≤ 1 := by linarith
  by_cases hab : a = b
  · subst a
    simp only [sub_self, abs_zero]
    positivity
  have hδ0 := lt_of_le_of_ne hδ (sub_ne_zero.mpr hab).symm
  have ha0 : 0 < a := by linarith
  have hw0 := ha0.trans_le haw
  let s := log (w/a)
  have hs : 0 ≤ s := Real.log_nonneg ((le_div_iff₀ ha0).mpr (by simpa using haw))
  have hbud : (a-b)*s^α ≤ (a-b)^(min α (1-α)) := by
    have hru : w/a ≤ 1/(a-b) := (div_le_div_iff₀ ha0 hδ0).mpr (by
      have hw₀ := hw0.le
      nlinarith only [mul_nonneg hw₀ hb,mul_le_mul_of_nonneg_right hw ha])
    have hlog := Real.log_le_log (div_pos hw0 ha0) hru
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hlog hα.le) hδ).trans
      (log_term_bound hδ0 hδ' hα)
  by_cases hb0 : b = 0
  · rw [hb0,sub_zero] at hbud ⊢
    unfold leaf
    simp only [zero_mul,sub_zero]
    rw [abs_of_nonneg (mul_nonneg ha (Real.rpow_nonneg hs α))]
    exact hbud.trans (by linarith only [Real.rpow_nonneg ha (min α (1-α))])
  have hb0' := lt_of_le_of_ne hb (Ne.symm hb0)
  let t := log (a/b)
  have ht : 0 ≤ t := Real.log_nonneg ((le_div_iff₀ hb0').mpr (by simpa using hba))
  have he : log (w/b) = s+t := by
    dsimp [s,t]
    rw [Real.log_div hw0.ne' hb0,Real.log_div hw0.ne' ha0.ne',Real.log_div ha0.ne' hb0]
    ring
  have ht' : t ≤ (a-b)/b := by
    have hh := Real.log_le_sub_one_of_pos (div_pos ha0 hb0')
    rw [sub_div,div_self hb0]
    exact hh
  have hbud2 : b*((s+t)^α - s^α) ≤ (a-b)^(min α (1-α)) := by
    have h1 := Real.rpow_add_le_add_rpow hs ht hα.le hα'
    have h2 := Real.rpow_le_rpow ht ht' hα.le
    have h3 : b*((a-b)/b)^α ≤ (a-b)^α := by
      rw [Real.div_rpow hδ hb]
      have hp := Real.rpow_pos_of_pos hb0' α
      have hm := Real.self_le_rpow_of_le_one hb (by linarith) hα'
      rw [show b*((a-b)^α / b^α) = (b / b^α)*(a-b)^α by ring]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hδ _) ((div_le_one hp).mpr hm)
    have h23 := (mul_le_mul_of_nonneg_left h2 hb).trans (h3.trans (short_pow hδ hδ' hα.le hα'))
    nlinarith only [mul_le_mul_of_nonneg_left h1 hb,h23]
  have hn : 0 ≤ b*((s+t)^α-s^α) :=
    mul_nonneg hb (sub_nonneg.mpr (Real.rpow_le_rpow hs (by linarith) hα.le))
  unfold leaf
  rw [he]
  change |a*s^α-b*(s+t)^α| ≤ _
  have ha_le : 0 ≤ (a-b)*s^α := mul_nonneg hδ (Real.rpow_nonneg hs _)
  apply abs_le.mpr
  constructor <;> nlinarith only [hbud,hbud2,hn,ha_le]

/-- Any two feasible mass pairs. The use of min is only to keep
constants elementary; it does not change the stretched exponent. -/
theorem leaf_stability {α a b w v : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haw : a ≤ w) (hbv : b ≤ v) (hw : w ≤ 1) (hv : v ≤ 1) :
    |leaf α w a - leaf α v b| ≤
      2*|a-b|^(min α (1-α)) + |w-v|^(min α (1-α)) := by
  wlog hwv : w ≤ v generalizing w v a b
  · have hh := this hb ha hbv haw hv hw (le_of_not_ge hwv)
    simpa only [abs_sub_comm] using hh
  have h1 := change_weight hα hα'.le ha haw hwv hv
  have hweight : |leaf α w a - leaf α v a| ≤ (v-w)^(min α (1-α)) := by
    rw [abs_sub_comm,abs_of_nonneg h1.1]
    exact h1.2
  have hmass : |leaf α v a - leaf α v b| ≤ 2*|a-b|^(min α (1-α)) := by
    by_cases hba : b ≤ a
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      exact change_joint hα hα'.le hb hba (haw.trans hwv) hv
    · rw [abs_sub_comm (leaf α v a),abs_sub_comm a b,
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hba))]
      exact change_joint hα hα'.le ha (le_of_not_ge hba) hbv hv
  rw [abs_sub_comm w v,abs_of_nonneg (sub_nonneg.mpr hwv)]
  exact (abs_sub_le (leaf α w a) (leaf α v a) (leaf α v b)).trans
    (by linarith only [hweight,hmass])

#print axioms leaf_stability
end FractionalSplits
