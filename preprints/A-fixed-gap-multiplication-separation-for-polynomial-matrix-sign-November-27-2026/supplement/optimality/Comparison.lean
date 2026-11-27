import Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set
namespace MatrixSign
noncomputable section

def signTarget (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma pade_neg (x : ℝ) : pade (-x) = -pade x := by
  unfold pade
  rw [neg_sq, neg_mul]

lemma pade_iterate_neg (q : ℕ) (x : ℝ) : pade^[q] (-x) = -pade^[q] x := by
  induction q with
  | zero => rfl
  | succ q ih => simpa only [Function.iterate_succ_apply',ih] using pade_neg (pade^[q] x)

theorem pade_uniform (q : ℕ) {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) (hx1 : |x| ≤ 1) :
    |pade^[q] x - signTarget x| ≤ (1-δ^2)^(9^q) := by
  have hh (y : ℝ) (hy : δ ≤ y) (hy1 : y ≤ 1) :
      |pade^[q] y - 1| ≤ (1-δ^2)^(9^q) := by
    have hpos := hδ.le.trans hy
    obtain ⟨hn,hu,he⟩ := pade_iterate q y hpos hy1
    have hsq : 0 ≤ 1-y^2 := by nlinarith [mul_nonneg hpos (sub_nonneg.mpr hy1)]
    have hs : 1-y^2 ≤ 1-δ^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+δ by linarith)]
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    calc
      _ ≤ 1-(pade^[q] y)^2 := by
        nlinarith [mul_nonneg hn (sub_nonneg.mpr hu)]
      _ ≤ _ := he.trans (pow_le_pow_left₀ hsq hs _)
  by_cases h : 0 ≤ x
  · simpa [signTarget,h] using hh x (by simpa [abs_of_nonneg h] using hx)
      (by simpa [abs_of_nonneg h] using hx1)
  · have hn := lt_of_not_ge h
    have H := hh (-x) (by simpa [abs_of_neg hn] using hx) (by simpa [abs_of_neg hn] using hx1)
    have heq : pade^[q] x - (-1) = -(pade^[q] (-x) - 1) := by rw [pade_iterate_neg]; ring
    simpa only [signTarget,if_neg h,heq,abs_neg] using H

def coefficient (δ : ℝ) : ℝ :=
  (-Real.log (1-δ^2))/(-Real.log (spread δ 1 / 4))

theorem cubic_cost_lower (q : ℕ) (cs : List (ℝ × ℝ)) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (h : ∀ x ∈ Icc δ 1, |cubicRun cs x - 1| ≤ (1-δ^2)^(9^q)) :
    (q : ℝ)*Real.log 9 + Real.log (coefficient δ) ≤ (cs.length : ℝ)*Real.log 2 := by
  let a := spread δ 1 / 4
  let b := 1-δ^2
  have ha : 0 < a := by
    unfold a spread
    exact div_pos (div_pos (sub_pos.mpr hδ1) (by linarith)) (by norm_num)
  have ha1 : a < 1 := by dsimp [a]; linarith [spread_le_one hδ hδ1.le]
  have hb : 0 < b := by dsimp [b]; nlinarith [mul_pos hδ (sub_pos.mpr hδ1)]
  have hb1 : b < 1 := by dsimp [b]; nlinarith [sq_pos_of_pos hδ]
  have hc := cubic_run_lower cs hδ hδ1.le (fun x hx =>
    (show abs (abs (cubicRun cs x)-1) ≤ |cubicRun cs x - 1| by simpa using abs_abs_sub_abs_le_abs_sub (cubicRun cs x) (1:ℝ)).trans (h x hx))
  change 4*a^(2^cs.length) ≤ b^(9^q) at hc
  have hc' : a^(2^cs.length) ≤ b^(9^q) := by
    linarith [pow_nonneg ha.le (2^cs.length)]
  have hl := Real.log_le_log (pow_pos ha _) hc'
  rw [Real.log_pow,Real.log_pow] at hl
  have hla := Real.log_neg ha ha1
  have hlb := Real.log_neg hb hb1
  have hcoef : 0 < coefficient δ := div_pos (neg_pos.mpr hlb) (neg_pos.mpr hla)
  have hd : coefficient δ * (9:ℝ)^q ≤ (2:ℝ)^cs.length := by
    change (-Real.log b)/(-Real.log a) * (9:ℝ)^q ≤ (2:ℝ)^cs.length
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (neg_pos.mpr hla)).2
    push_cast at hl
    linarith
  have hlogs := Real.log_le_log (mul_pos hcoef (by positivity)) hd
  rw [Real.log_mul hcoef.ne' (by positivity),Real.log_pow,Real.log_pow] at hlogs
  linarith

/-- Five nonscalar products, with all other operations affine in available registers. -/
def padeCircuit (x : ℝ) : ℝ :=
  let c := (6435:ℝ)/32768
  let a0 := 1/c
  let a1 := (1/2)/c
  let a2 := (3/8)/c
  let a3 := (5/16)/c
  let a4 := (35/128)/c
  let a5 := (63/256)/c
  let a6 := (231/1024)/c
  let a7 := (429/2048)/c
  let u3 := a7/2
  let u2 := (a6-u3^2)/2
  let u1 := (a5-2*u3*u2)/2
  let u0 := (a4+1-2*u3*u1-u2^2)/2
  let v1 := (2*u3*u0+2*u2*u1-a3)/2
  let y := 1 - x*x
  let z := y*y
  let w := z*(z+u3*y)
  let U := w+u2*z+u1*y+u0
  let V := z+v1*y
  let W := (U+V)*(U-V)
  x*(c*(W+(a0-u0^2)+(a1-2*u0*u1)*y+(a2-u1^2-2*u0*u2+v1^2)*z))

theorem padeCircuit_eq : padeCircuit = pade := by
  funext x
  unfold padeCircuit pade padeQ
  dsimp
  ring

theorem equal_budget_separation {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 →
        |padeCircuit^[2*n] x - signTarget x| ≤ (1-δ^2)^(9^(2*n))) ∧
      ∀ cs : List (ℝ × ℝ), cs.length ≤ 5*n →
        ∃ x ∈ Icc δ 1, (1-δ^2)^(9^(2*n)) < |cubicRun cs x - 1| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : 0 < 2*Real.log 9 - 5*Real.log 2 := by
    have h := Real.log_lt_log (show 0 < (2:ℝ)^5 by positivity)
      (show (2:ℝ)^5 < (9:ℝ)^2 by norm_num)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num at h
    linarith
  let g := 2*Real.log 9 - 5*Real.log 2
  obtain ⟨N,hN⟩ := exists_nat_gt (-Real.log (coefficient δ)/g)
  refine ⟨N,?_⟩
  intro n hn
  refine ⟨?_,?_⟩
  · rw [padeCircuit_eq]
    exact fun _ hx hx1 => pade_uniform _ hδ hx hx1
  · intro cs hc
    by_contra! h
    have hcost := cubic_cost_lower (2*n) cs hδ hδ1 h
    have hNg := (div_lt_iff₀ hgap).1 hN
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_right hn' hgap.le
    have hc' : (cs.length:ℝ) ≤ 5*(n:ℝ) := by exact_mod_cast hc
    have hh' := mul_le_mul_of_nonneg_right hc' hlog2.le
    push_cast at hcost
    nlinarith only [hNg,hh,hh',hcost]

#print axioms pade_uniform
#print axioms cubic_cost_lower
#print axioms padeCircuit_eq
#print axioms equal_budget_separation
end
end MatrixSign
