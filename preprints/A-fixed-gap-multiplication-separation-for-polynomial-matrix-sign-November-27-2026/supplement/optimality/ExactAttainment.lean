import Attain
import CompositionOrder

open Polynomial
namespace MatrixSign.Optimality
noncomputable section

lemma orders_dominate {p : RP} {a b : ℕ} (h : Endpoints p a b) (h1 : p.eval 1 = 1) :
    a ≤ orderAt p 0 ∧ b ≤ orderAt p 1 := by
  unfold orderAt
  constructor
  · rw [le_rootMultiplicity_iff (center_ne_zero h.1 h1 0)]
    simpa [h.1] using h.2.2.1
  · rw [le_rootMultiplicity_iff (center_ne_zero h.1 h1 1)]
    simpa [C_1] using h.2.2.2

theorem sharp_balanced_pair :
    ∃ p q : RP, StageValid (4,p) ∧ StageValid (4,q) ∧
      orderAt (p.comp q) 0 = 60 ∧ orderAt (p.comp q) 1 = 60 := by
  obtain ⟨p,hp0,hp1,hp,eP⟩ := sharp_four_product_endpoints
  let q := C (p.eval 1)-p.comp (1-X)
  have eQ := reflectEndpoints eP
  have hq0 : q.eval 0 = 0 := eQ.1
  have hq1 : q.eval 1 = 1 := by dsimp [q]; simp [eval_sub,eval_comp,hp0,hp1]
  have hq : ProductBudget 4 q := reflectBudget hp
  have ⟨hpl,hpr⟩ := orders_dominate eP hp1
  have hqdom := orders_dominate (show Endpoints q 10 6 from eQ) hq1
  change 10 ≤ orderAt q 0 ∧ 6 ≤ orderAt q 1 at hqdom
  obtain ⟨hql,hqr⟩ := hqdom
  have ⟨_,_,heP⟩ := endpoint_orders hp0 hp1
  have ⟨_,_,heQ⟩ := endpoint_orders hq0 hq1
  have hpc := four_product_endpoint_ceiling hp heP
  have hqc := four_product_endpoint_ceiling hq heQ
  have hpl' : orderAt p 0 = 6 := by
    by_contra h
    have hh := Nat.mul_le_mul (show 7 ≤ orderAt p 0 by omega) hpr
    omega
  have hpr' : orderAt p 1 = 10 := by rw [hpl'] at hpc; omega
  have hql' : orderAt q 0 = 10 := by
    by_contra h
    have hh := Nat.mul_le_mul (show 11 ≤ orderAt q 0 by omega) hqr
    omega
  have hqr' : orderAt q 1 = 6 := by rw [hql'] at hqc; omega
  refine ⟨p,q,⟨show 1 ≤ 4 by decide,show 4 ≤ 4 by decide,hp,hp0,hp1⟩,⟨show 1 ≤ 4 by decide,show 4 ≤ 4 by decide,hq,hq0,hq1⟩,?_,?_⟩
  · rw [order_comp p q 0 (center_ne_zero hp0 hp1 _) (center_ne_zero hq0 hq1 _),hq0,hpl',hql']
  · rw [order_comp p q 1 (center_ne_zero hp0 hp1 _) (center_ne_zero hq0 hq1 _),hq1,hpr',hqr']

#print axioms sharp_balanced_pair
end
end MatrixSign.Optimality
