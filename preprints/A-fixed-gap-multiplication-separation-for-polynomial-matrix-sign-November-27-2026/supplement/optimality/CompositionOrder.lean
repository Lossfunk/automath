import Optimality
import Mathlib.Algebra.Polynomial.Roots

open Polynomial
namespace MatrixSign.Optimality
noncomputable section

def orderAt (p : RP) (x : ℝ) : ℕ := (p-C (p.eval x)).rootMultiplicity x

lemma center_ne_zero {p : RP} (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 1) (x : ℝ) :
    p-C (p.eval x) ≠ 0 := by
  intro hz
  have he := sub_eq_zero.mp hz
  have hL := congrArg (eval (0:ℝ)) he
  have hU := congrArg (eval (1:ℝ)) he
  simp only [h0,h1,eval_C] at hL hU
  linarith

theorem order_comp (p q : RP) (x : ℝ) (hp : p-C (p.eval (q.eval x)) ≠ 0)
    (hq : q-C (q.eval x) ≠ 0) :
    orderAt (p.comp q) x = orderAt p (q.eval x)*orderAt q x := by
  obtain ⟨U,hU,hUn⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp (q.eval x)
  obtain ⟨V,hV,hVn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hq x
  let a := orderAt p (q.eval x)
  let b := orderAt q x
  change p-C (p.eval (q.eval x)) = _^a*U at hU
  change q-C (q.eval x) = _^b*V at hV
  have hUU := congrArg (fun z : RP => z.comp q) hU
  simp only [sub_comp,C_comp,mul_comp,pow_comp,X_comp] at hUU
  rw [hV,mul_pow,←pow_mul] at hUU
  have hh : ¬ IsRoot (V^a*U.comp q) x := by
    rw [dvd_iff_isRoot] at hVn hUn
    exact show (V^a*U.comp q).eval x ≠ 0 from by
      rw [eval_mul,eval_pow,eval_comp]
      exact mul_ne_zero (pow_ne_zero _ hVn) hUn
  have hn : V^a*U.comp q ≠ 0 := by intro hz; apply hh; simp [hz,IsRoot]
  unfold orderAt
  rw [eval_comp,hUU, mul_assoc, mul_comm ((X-C x)^(b*a)),
    rootMultiplicity_mul_X_sub_C_pow hn, rootMultiplicity_eq_zero hh,zero_add,Nat.mul_comm b a]
  rfl

lemma endpoint_orders {p : RP} (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 1) :
    (0 < orderAt p 0) ∧ (0 < orderAt p 1) ∧ Endpoints p (orderAt p 0) (orderAt p 1) := by
  have h (x : ℝ) : 0 < orderAt p x :=
    rootMultiplicity_pos'.2 ⟨center_ne_zero h0 h1 x, by simp [IsRoot,eval_sub]⟩
  refine ⟨h 0,h 1,h0,by rw [h1]; norm_num,?_,?_⟩
  · have heq := pow_rootMultiplicity_dvd (p-C (p.eval 0)) 0
    simpa [h0,orderAt] using heq
  · simpa [C_1] using pow_rootMultiplicity_dvd (p-C (p.eval 1)) 1

lemma stage_rate {p : RP} {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 4) (h : ProductBudget n p)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 1) :
    (orderAt p 0*orderAt p 1)^4 ≤ 60^n := by
  have ⟨ha,hb,he⟩ := endpoint_orders h0 h1
  interval_cases n
  · exact (Nat.pow_le_pow_left (one_product_ceiling h he ha hb) _).trans (by decide)
  · exact (Nat.pow_le_pow_left (two_products_ceiling h he ha hb) _).trans (by decide)
  · exact (Nat.pow_le_pow_left (three_products_ceiling h he ha hb) _).trans (by decide)
  · exact Nat.pow_le_pow_left (four_product_endpoint_ceiling h he) _

def stages (L : List (ℕ × RP)) : RP :=
  match L with
  | [] => X
  | (_,p)::tail => p.comp (stages tail)

def StageValid (np : ℕ × RP) : Prop :=
  1 ≤ np.1 ∧ np.1 ≤ 4 ∧ ProductBudget np.1 np.2 ∧ np.2.eval 0 = 0 ∧ np.2.eval 1 = 1

theorem composition_order_bound (L : List (ℕ × RP)) (h : ∀ np ∈ L, StageValid np) :
    (stages L).eval 0 = 0 ∧ (stages L).eval 1 = 1 ∧
      (orderAt (stages L) 0 * orderAt (stages L) 1)^4 ≤ 60^(L.map Prod.fst).sum := by
  induction L with
  | nil =>
    have horder0 : orderAt X 0 = 1 := by
      simpa [orderAt] using rootMultiplicity_X_sub_C_pow (0:ℝ) 1
    have horder1 : orderAt X 1 = 1 := by
      simpa [orderAt] using rootMultiplicity_X_sub_C_pow (1:ℝ) 1
    simp [stages,horder0,horder1]
  | cons np tl ih =>
    obtain ⟨n,p⟩ := np
    obtain ⟨hn,hn',hb,h0,h1⟩ := h (n,p) (by simp)
    obtain ⟨hg0,hg1,hg⟩ := ih (fun j hj => h j (by simp [hj]))
    have he (x : ℝ) := order_comp p (stages tl) x
      (center_ne_zero h0 h1 ((stages tl).eval x)) (center_ne_zero hg0 hg1 x)
    simp only [stages,eval_comp,hg0,hg1,List.map_cons,List.sum_cons]
    refine ⟨h0,h1,?_⟩
    rw [he 0,he 1,hg0,hg1,pow_add]
    have eq (a b c d : ℕ) : ((a*b)*(c*d))^4 = (a*c)^4*(b*d)^4 := by rw [←mul_pow]; ring
    rw [eq]
    exact Nat.mul_le_mul (stage_rate hn hn' hb h0 h1) hg

theorem balanced_endpoint_ceiling (L : List (ℕ × RP)) (h : ∀ np ∈ L, StageValid np) :
    (min (orderAt (stages L) 0) (orderAt (stages L) 1))^8 ≤ 60^(L.map Prod.fst).sum := by
  obtain ⟨_,_,hh⟩ := composition_order_bound L h
  have hm := Nat.mul_le_mul (min_le_left (orderAt (stages L) 0) (orderAt (stages L) 1))
    (min_le_right (orderAt (stages L) 0) (orderAt (stages L) 1))
  exact (show _ ≤ _ from (by
    have he := Nat.pow_le_pow_left hm 4
    rw [← pow_two, ← pow_mul] at he
    exact he)).trans hh

#print axioms balanced_endpoint_ceiling
end
end MatrixSign.Optimality
