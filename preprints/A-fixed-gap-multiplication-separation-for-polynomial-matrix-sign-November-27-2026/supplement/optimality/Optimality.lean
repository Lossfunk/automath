import Families
import Gates
import Mathlib.Tactic.IntervalCases

open Polynomial
namespace MatrixSign.Optimality
noncomputable section

lemma scaleEndpoints {p : RP} {a b : ℕ} (h : Endpoints p a b) {z : ℝ} (hz : z ≠ 0) :
    Endpoints (C z*p) a b := by
  refine ⟨by simp [eval_mul,h.1], by simpa [eval_mul,hz] using h.2.1,?_,?_⟩
  · exact dvd_mul_of_dvd_right h.2.2.1 _
  · rw [eval_mul,eval_C,C_mul,← mul_sub]
    exact dvd_mul_of_dvd_right h.2.2.2 _

lemma reflectEndpoints {p : RP} {a b : ℕ} (h : Endpoints p a b) :
    Endpoints (C (p.eval 1)-p.comp (1-X)) b a := by
  have heval : (C (p.eval 1)-p.comp (1-X)).eval 1 = p.eval 1 := by
    simp [eval_sub,eval_comp,h.1]
  refine ⟨by simp [eval_sub,eval_comp], by rw [heval]; exact h.2.1,?_,?_⟩
  · obtain ⟨k,hk⟩ := h.2.2.2
    have heq := congrArg (fun q : RP => q.comp (1-X)) hk
    simp only [sub_comp,C_comp,mul_comp,pow_comp,X_comp,one_comp,sub_sub_cancel_left] at heq
    refine ⟨-((-1 : RP)^b*k.comp (1-X)),?_⟩
    have hpow : (-X : RP)^b = (-1)^b*X^b := by
      rw [show (-X : RP) = (-1)*X by ring,mul_pow]
    rw [hpow] at heq
    linear_combination -heq
  · obtain ⟨k,hk⟩ := h.2.2.1
    have heq := congrArg (fun q : RP => q.comp (1-X)) hk
    simp only [mul_comp,pow_comp,X_comp] at heq
    rw [heval]
    refine ⟨-((-1 : RP)^a*k.comp (1-X)),?_⟩
    have hpow : (1-X : RP)^a = (-1)^a*(X-1)^a := by
      rw [show (1-X : RP) = (-1)*(X-1) by ring,mul_pow]
    rw [hpow] at heq
    linear_combination -heq

lemma degHigh_of_orders {p : RP} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : Endpoints p a b)
    (hProd : 60 < a*b) : 15 ≤ p.natDegree := by
  have hd := endpoint_degree ha hb he
  by_contra! hh
  have hsum : a+b ≤ 15 := by omega
  have ha' : a ≤ 15 := by omega
  interval_cases a <;> simp_all <;> omega

private theorem ordered_four_product {p : RP} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (h : ProductBudget 4 p) (he : Endpoints p a b) : a*b ≤ 60 := by
  by_contra! hn
  have hd := degHigh_of_orders ha hb he hn
  obtain ⟨z,hz,hm,⟨hN⟩⟩ := normal_form_of_budget h hd
  exact (not_lt_of_ge (ordered_families_bound ha hb hab (scaleEndpoints he hz)
    (product_bound (scaleBudget h z)) hm hN)) hn

/-- No real four-product endpoint-preserving polynomial has endpoint-order product above 60. -/
theorem four_product_endpoint_ceiling {p : RP} {a b : ℕ}
    (h : ProductBudget 4 p) (he : Endpoints p a b) : a*b ≤ 60 := by
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · by_cases hab : a ≤ b
      · exact ordered_four_product ha hb hab h he
      · rw [Nat.mul_comm]
        exact ordered_four_product hb ha (by omega) (reflectBudget h) (reflectEndpoints he)
    · have hz : b = 0 := by omega
      simp [hz]
  · have hz : a = 0 := by omega
    simp [hz]

private theorem small_ceil_aux {p : RP} {a b n c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ProductBudget n p) (he : Endpoints p a b)
    (hm : ∀ a b : ℕ, a+b ≤ 2^n+1 → a*b ≤ c) : a*b ≤ c :=
  hm a b ((endpoint_degree ha hb he).trans (Nat.add_le_add_right (product_bound h) _))

theorem one_product_ceiling {p : RP} {a b : ℕ}
    (h : ProductBudget 1 p) (he : Endpoints p a b) (ha : 0 < a) (hb : 0 < b) : a*b ≤ 2 := by
  apply small_ceil_aux ha hb h he
  intro a b hs
  have hh : a ≤ 3 := by omega
  interval_cases a <;> simp_all <;> omega

theorem two_products_ceiling {p : RP} {a b : ℕ}
    (h : ProductBudget 2 p) (he : Endpoints p a b) (ha : 0 < a) (hb : 0 < b) : a*b ≤ 6 := by
  apply small_ceil_aux ha hb h he
  intro a b hs
  have hh : a ≤ 5 := by omega
  interval_cases a <;> simp_all <;> omega

theorem three_products_ceiling {p : RP} {a b : ℕ}
    (h : ProductBudget 3 p) (he : Endpoints p a b) (ha : 0 < a) (hb : 0 < b) : a*b ≤ 20 := by
  apply small_ceil_aux ha hb h he
  intro a b hs
  have hh : a ≤ 9 := by omega
  interval_cases a <;> simp_all <;> omega

#print axioms four_product_endpoint_ceiling
end
end MatrixSign.Optimality
