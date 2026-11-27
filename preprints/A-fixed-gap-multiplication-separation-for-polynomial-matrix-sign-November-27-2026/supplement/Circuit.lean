import Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace MatrixSign.Supplement
noncomputable section
set_option maxHeartbeats 2000000

def U (t H x : ℝ) : ℝ :=
  u0 t H + u1 t*x + u2 t*x^2 + u3 t*x^3 + u4 t*x^4 +
  u5 t*x^5 + u6 t*x^6 + u7 t*x^7 + x^8

def low1 (t H : ℝ) : ℝ := 2*u0 t H*u1 t
def low2 (t H : ℝ) : ℝ := 2*u0 t H*u2 t+(u1 t)^2

lemma expansionU (t H x : ℝ) (ht : I t = 0) :
    U t H x ^ 2 = Q t x + (u0 t H)^2 + low1 t H*x + low2 t H*x^2 +
      D3 t H*x^3 + D4 t H*x^4 + D5 t H*x^5 +
      (D6 t H-p6 t)*x^6 + u7 t*H*x^7 + H*x^8 := by
  have h7 : 2*u0 t H*u7 t + C7 t = p7 t + u7 t*H := by
    unfold u0
    unfold I at ht
    linear_combination ht
  have h8 : 2*u0 t H + C8 t = p8 t + H := by unfold u0; ring
  have h9 : 2*u1 t*1 + 2*u2 t*u7 t + 2*u3 t*u6 t + 2*u4 t*u5 t = p9 t := by unfold u1 u2 u3 u4 u5 u6 u7 p9; ring
  have h10 : 2*u2 t*1 + 2*u3 t*u7 t + 2*u4 t*u6 t + u5 t*u5 t = p10 t := by unfold u2 u3 u4 u5 u6 u7 p10; ring
  have h11 : 2*u3 t*1 + 2*u4 t*u7 t + 2*u5 t*u6 t = p11 t := by unfold u3 u4 u5 u6 u7 p11; ring
  have h12 : 2*u4 t*1 + 2*u5 t*u7 t + u6 t*u6 t = p12 t := by unfold u4 u5 u6 u7 p12; ring
  have h13 : 2*u5 t*1 + 2*u6 t*u7 t = p13 t := by unfold u5 u6 u7 p13; ring
  have h14 : 2*u6 t*1 + u7 t*u7 t = p14 t := by unfold u6 u7 p14; ring
  have h15 : 2*u7 t*1 = p15 t := by unfold u7 p15; ring
  calc
    U t H x ^ 2 = u0 t H ^ 2 + low1 t H*x + low2 t H*x^2 + D3 t H*x^3 + D4 t H*x^4 + D5 t H*x^5 + D6 t H*x^6 + (2*u0 t H*u7 t+C7 t)*x^7 + (2*u0 t H+C8 t)*x^8 + (2*u1 t*1 + 2*u2 t*u7 t + 2*u3 t*u6 t + 2*u4 t*u5 t)*x^9 + (2*u2 t*1 + 2*u3 t*u7 t + 2*u4 t*u6 t + u5 t*u5 t)*x^10 + (2*u3 t*1 + 2*u4 t*u7 t + 2*u5 t*u6 t)*x^11 + (2*u4 t*1 + 2*u5 t*u7 t + u6 t*u6 t)*x^12 + (2*u5 t*1 + 2*u6 t*u7 t)*x^13 + (2*u6 t*1 + u7 t*u7 t)*x^14 + (2*u7 t*1)*x^15 + x^16 := by unfold U low1 low2 D3 D4 D5 D6 C7 C8; ring
    _ = _ := by rw [h7, h8, h9, h10, h11, h12, h13, h14, h15]; unfold Q p16; ring

/-- A specified four-product circuit with affine combinations free. -/
def FourCircuit (f : ℝ → ℝ) : Prop :=
  ∃ w a b c d e g d0 d1 d2 v0 v1 v2 k0 k1 k2 k3 : ℝ,
    ∀ x : ℝ,
      let z := x*x
      let W := z*(z+w*x)
      let r := (W+a*z+b*x+c)*(W+d*z+e*x+g)
      let U := r+d0+d1*x+d2*z
      let V := v0*W+v1*z+v2*x
      f x = (U+V)*(U-V) + k0 + k1*x + k2*z + k3*W

theorem circuit_at_roots (t H : ℝ) (hI : I t = 0) (hJ : J t H = 0) (hH : 0 < H) :
    FourCircuit (Q t) := by
  let w₀ := w t
  let v := Real.sqrt H
  let a := A t H / v
  let b := B t H / v
  have hv : v ^ 2 = H := Real.sq_sqrt hH.le
  have hne : v ≠ 0 := (Real.sqrt_pos.2 hH).ne'
  have ha : v*a = A t H := by dsimp [a]; field_simp
  have hb : v*b = B t H := by dsimp [b]; field_simp
  have h6 : D6 t H-p6 t = w₀^2*H+2*A t H := by
    unfold A
    dsimp [w₀]
    ring
  have h5 : D5 t H = 2*B t H+2*w₀*A t H := by
    unfold B
    dsimp [w₀]
    ring
  let k := -D4 t H+2*w₀*B t H+a^2
  have hkv : -D3 t H+2*a*b = k*w₀ := by
    apply (mul_left_cancel₀ hH.ne' : H*(-D3 t H+2*a*b) = H*(k*w₀) → _)
    have haa : H*a^2 = (A t H)^2 := by
      conv_lhs => rw [← hv, ← mul_pow]
      rw [ha]
    have hab : H*(a*b) = A t H*B t H := by
      conv_lhs => rw [← hv]
      rw [← ha, ← hb]; ring
    unfold J at hJ
    change H*(-D3 t H+2*a*b) = H*((-D4 t H+2*w₀*B t H+a^2)*w₀)
    linear_combination hJ + 2*hab - w₀*haa
  let c3 := u7 t/2
  let c2 := (u6 t-c3^2)/2
  let c1 := (u5 t-2*c3*c2)/2
  let c0 := (u4 t+1-2*c3*c1-c2^2)/2
  let e1 := (2*c3*c0+2*c2*c1-u3 t)/2
  refine ⟨w₀,c2+1,c1+e1,c0,c2-1,c1-e1,c0,
    u0 t H-c0^2,u1 t-2*c0*c1,u2 t-c1^2-2*c0*c2+e1^2,
    v,a,b,-(u0 t H)^2,-low1 t H,b^2-low2 t H,k,?_⟩
  intro x
  have hcore := three_product_eval (u0 t H) (u1 t) (u2 t) (u3 t) (u4 t)
    (u5 t) (u6 t) (u7 t) x
  dsimp only at hcore
  have hu :
      (x*x*(x*x+w₀*x)+(c2+1)*(x*x)+(c1+e1)*x+c0) *
      (x*x*(x*x+w₀*x)+(c2-1)*(x*x)+(c1-e1)*x+c0)
        +(u0 t H-c0^2)+(u1 t-2*c0*c1)*x+
        (u2 t-c1^2-2*c0*c2+e1^2)*(x*x) = U t H x := by
    unfold U
    dsimp [c0,c1,c2,c3,e1,w₀,w]
    linear_combination -hcore
  dsimp only
  rw [hu]
  have hu2 := expansionU t H x hI
  rw [h5,h6, ← ha, ← hb] at hu2
  have hj := hkv
  unfold k at hj ⊢
  rw [← hb] at hj ⊢
  have hw : u7 t = 2*w₀ := by dsimp [w₀,w]; ring
  rw [hw] at hu2
  linear_combination -hu2 + x^3*hj + (x^4+w₀*x^3)^2*hv

theorem exists_four_product_polynomial :
    ∃ t ∈ Set.Icc left right, FourCircuit (Q t) := by
  obtain ⟨t,ht,H,hH,hi,hj⟩ := exists_parameters
  exact ⟨t,ht,circuit_at_roots t H hi hj (lt_of_lt_of_le (by norm_num) hH.1)⟩

#print axioms exists_four_product_polynomial
end
end MatrixSign.Supplement
