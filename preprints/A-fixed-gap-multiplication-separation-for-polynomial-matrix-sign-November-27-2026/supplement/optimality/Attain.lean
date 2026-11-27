import Optimality
import BudgetAlgebra
import Bounds

open Polynomial
namespace MatrixSign.Optimality
noncomputable section
set_option maxHeartbeats 1600000

local instance : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective

def witnessP (t : ℝ) : RP := C ((0 : ℝ)+((-8 : ℝ)/3)*t)*(X)^6 + C (((-16 : ℝ)/7)+((144 : ℝ)/7)*t)*(X)^7 + C ((18 : ℝ)+(-72 : ℝ)*t)*(X)^8 + C ((-64 : ℝ)+((448 : ℝ)/3)*t)*(X)^9 + C (((672 : ℝ)/5)+((-1008 : ℝ)/5)*t)*(X)^10 + C (((-2016 : ℝ)/11)+((2016 : ℝ)/11)*t)*(X)^11 + C ((168 : ℝ)+(-112 : ℝ)*t)*(X)^12 + C (((-1344 : ℝ)/13)+((576 : ℝ)/13)*t)*(X)^13 + C (((288 : ℝ)/7)+((-72 : ℝ)/7)*t)*(X)^14 + C (((-48 : ℝ)/5)+((16 : ℝ)/15)*t)*(X)^15 + C ((1 : ℝ))*(X)^16

lemma witness_eval (t x : ℝ) : (witnessP t).eval x = Supplement.Q t x := by
  unfold witnessP Supplement.Q Supplement.p6 Supplement.p7 Supplement.p8 Supplement.p9 Supplement.p10
    Supplement.p11 Supplement.p12 Supplement.p13 Supplement.p14 Supplement.p15 Supplement.p16
  norm_num [eval_add,eval_mul,eval_pow,eval_C]

lemma witnessEndpoints (t : ℝ) (ht : 0 < t) : Endpoints (witnessP t) 6 10 := by
  have h0 : (witnessP t).eval 0 = 0 := by norm_num [witnessP,eval_add,eval_mul,eval_pow,eval_C]
  have h1 : (witnessP t).eval 1 = -(Supplement.beta6*t+Supplement.beta7) := by
    unfold witnessP Supplement.beta6 Supplement.beta7
    norm_num [eval_add,eval_mul,eval_pow,eval_C]
    ring
  have hpos : 0 < Supplement.beta6*t+Supplement.beta7 := by
    unfold Supplement.beta6 Supplement.beta7
    positivity
  refine ⟨h0,by rw [h1]; linarith,?_,?_⟩
  · refine ⟨C ((0 : ℝ)+((-8 : ℝ)/3)*t) + C (((-16 : ℝ)/7)+((144 : ℝ)/7)*t)*(X)^1 + C ((18 : ℝ)+(-72 : ℝ)*t)*(X)^2 + C ((-64 : ℝ)+((448 : ℝ)/3)*t)*(X)^3 + C (((672 : ℝ)/5)+((-1008 : ℝ)/5)*t)*(X)^4 + C (((-2016 : ℝ)/11)+((2016 : ℝ)/11)*t)*(X)^5 + C ((168 : ℝ)+(-112 : ℝ)*t)*(X)^6 + C (((-1344 : ℝ)/13)+((576 : ℝ)/13)*t)*(X)^7 + C (((288 : ℝ)/7)+((-72 : ℝ)/7)*t)*(X)^8 + C (((-48 : ℝ)/5)+((16 : ℝ)/15)*t)*(X)^9 + C ((1 : ℝ))*(X)^10,?_⟩
    apply Polynomial.funext
    intro x
    unfold witnessP
    norm_num [eval_sub,eval_add,eval_mul,eval_pow,eval_C]
    ring
  · refine ⟨C (((8 : ℝ)/5)+((8 : ℝ)/5)*t) + C (((96 : ℝ)/11)+((80 : ℝ)/11)*t)*(X-1)^1 + C ((20 : ℝ)+((40 : ℝ)/3)*t)*(X-1)^2 + C (((320 : ℝ)/13)+((160 : ℝ)/13)*t)*(X-1)^3 + C (((120 : ℝ)/7)+((40 : ℝ)/7)*t)*(X-1)^4 + C (((32 : ℝ)/5)+((16 : ℝ)/15)*t)*(X-1)^5 + C ((1 : ℝ))*(X-1)^6,?_⟩
    apply Polynomial.funext
    intro x
    unfold witnessP
    norm_num [eval_sub,eval_add,eval_mul,eval_pow,eval_C]
    ring

lemma witnessBudget (t : ℝ) (hC : Supplement.FourCircuit (Supplement.Q t)) :
    ProductBudget 4 (witnessP t) := by
  obtain ⟨w,a,b,c,d,e,g,d0,d1,d2,v0,v1,v2,k0,k1,k2,k3,h⟩ := hC
  let z : RP := X*X
  have hx : AffineRegisters [] X := regInput []
  have hZ : Registers 1 [z] := Registers.gate Registers.nil hx hx
  have hz : AffineRegisters [z] z := regLatest z []
  let W : RP := z*(z+C w*X)
  have hW : Registers 2 [W,z] := Registers.gate hZ hz (regAdd hz (regScale (regInput [z]) w))
  have hww := regLatest W [z]
  have hzz := regExtend hz W
  have hxx := regInput [W,z]
  let F := W+C a*z+C b*X+C c
  let G := W+C d*z+C e*X+C g
  let r := F*G
  have hF := regAdd (regAdd (regAdd hww (regScale hzz a)) (regScale hxx b)) (regConstant [W,z] c)
  have hG := regAdd (regAdd (regAdd hww (regScale hzz d)) (regScale hxx e)) (regConstant [W,z] g)
  have hRR : Registers 3 [r,W,z] := Registers.gate hW hF hG
  let U := r+C d0+C d1*X+C d2*z
  let V := C v0*W+C v1*z+C v2*X
  have hU : AffineRegisters [r,W,z] U := regAdd (regAdd (regAdd (regLatest r [W,z])
      (regConstant [r,W,z] d0)) (regScale (regInput _) d1)) (regScale (regExtend hzz r) d2)
  have hV : AffineRegisters [r,W,z] V := regExtend (regAdd (regAdd (regScale hww v0)
      (regScale hzz v1)) (regScale hxx v2)) r
  let out := (U+V)*(U-V)
  have hUV : AffineRegisters [r,W,z] (U-V) := by
    simpa [C_neg, sub_eq_add_neg] using regAdd hU (regScale hV (-1))
  have hOut : Registers 4 [out,r,W,z] := Registers.gate hRR (regAdd hU hV) hUV
  have hr : AffineRegisters [out,r,W,z] (out+C k0+C k1*X+C k2*z+C k3*W) :=
    regAdd (regAdd (regAdd (regAdd (regLatest out [r,W,z]) (regConstant _ k0)) (regScale (regInput _) k1))
      (regScale (regExtend (regExtend hzz r) out) k2)) (regScale (regExtend (regExtend hww r) out) k3)
  have eq : witnessP t = out+C k0+C k1*X+C k2*z+C k3*W := by
    apply Polynomial.funext
    intro x
    rw [witness_eval]
    dsimp [out,U,V,r,F,G,W,z]
    simp only [eval_add,eval_sub,eval_mul,eval_C,eval_X]
    exact h x
  exact ⟨_,hOut,eq ▸ hr⟩

/-- The order-product ceiling is attained by a real stage fixing 0 and 1. -/
theorem sharp_four_product_endpoints :
    ∃ p : RP, p.eval 0 = 0 ∧ p.eval 1 = 1 ∧ ProductBudget 4 p ∧ Endpoints p 6 10 := by
  obtain ⟨t,ht,hC⟩ := Supplement.exists_four_product_polynomial
  have htp := (show 0 < Supplement.left by norm_num [Supplement.left]).trans_le ht.1
  have hE := witnessEndpoints t htp
  have hB := witnessBudget t hC
  let z := ((witnessP t).eval 1)⁻¹
  have hEn := scaleEndpoints hE (inv_ne_zero (show (witnessP t).eval 1 ≠ 0 from hE.2.1))
  refine ⟨C z*witnessP t, hEn.1, ?_, scaleBudget hB z, hEn⟩
  rw [eval_mul,eval_C]
  exact inv_mul_cancel₀ hE.2.1

#print axioms sharp_four_product_endpoints
end
end MatrixSign.Optimality
