import Oracle

open scoped BigOperators
open Finset
namespace NoisyProduct

theorem dotT_symm {q : ℕ} (x y : Tensor q) : dotT x y = dotT y x := by
  unfold dotT; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _

theorem cs_sq {q : ℕ} (x y : Tensor q) : (dotT x y)^2 ≤ normSq x * normSq y := by
  unfold normSq dotT
  simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

theorem abs_dotT_le {q : ℕ} (x y : Tensor q) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : normSq x ≤ a^2) (hy : normSq y ≤ b^2) :
    |dotT x y| ≤ a*b := by
  have hnn (v : Tensor q) : 0≤normSq v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h1 := mul_le_mul hx hy (hnn y) (sq_nonneg a)
  have he := (cs_sq x y).trans h1
  have h2 : 0≤a*b := mul_nonneg ha hb
  by_contra hn
  have hbad := lt_of_not_ge hn
  have hs := sq_lt_sq' (by have := abs_nonneg (dotT x y); linarith : -|dotT x y| < a*b)
    hbad
  rw [sq_abs, mul_pow] at hs
  linarith

theorem dotT_add_right {q : ℕ} (x y e : Tensor q) :
    dotT x (y+e) = dotT x y + dotT x e := by
  simp only [dotT, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem normSq_add {q : ℕ} (y e : Tensor q) :
    normSq (y+e) = normSq y + 2*dotT y e + normSq e := by
  unfold normSq
  rw [dotT_add_right, dotT_symm (y+e) y, dotT_symm (y+e) e,
    dotT_add_right, dotT_add_right, dotT_symm e y]
  ring

theorem spike_score {q : ℕ} (a : ℝ) (u : Fin q → Plane) (x : Tensor q) :
    dotT x (spike a u x) = a * dotT (productVec u) x ^ 2 := by
  conv_lhs => rw [dotT]
  conv_lhs =>
    enter [2,i]
    rw [show x i * spike a u x i = (a * dotT (productVec u) x) * (productVec u i * x i) by unfold spike; ring]
  rw [← Finset.mul_sum]
  change a * dotT (productVec u) x * dotT (productVec u) x = _
  ring

noncomputable def ratioEstimate {q : ℕ} (x y : Tensor q) : ℝ :=
  normSq y / dotT x y

theorem exact_ratio {q : ℕ} (a : ℝ) (ha : 0 < a) (u : Fin q → Plane)
    (hu : ∀ j, Unit (u j)) (x : Tensor q) (h : dotT (productVec u) x ≠ 0) :
    ratioEstimate x (spike a u x) = a := by
  unfold ratioEstimate
  rw [spike_norm a u hu, spike_score, div_eq_iff (mul_ne_zero ha.ne' (pow_ne_zero _ h))]
  ring

theorem local_midpoint_overlap (t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    1/2 ≤ ip (chart t) (chart (1/2)) := by
  have hs : 0 ≤ (chart t).1 ∧ 0 ≤ (chart t).2 := by
    have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    exact ⟨div_nonneg (sub_nonneg.mpr ht2) (by positivity),
      by unfold chart; exact div_nonneg (mul_nonneg (by norm_num) ht0) (by positivity)⟩
  have hs' : (chart t).1 + (chart t).2 ≥ 1 := by
    have hh := unit_chart t
    unfold Unit ip at hh
    have hm := mul_nonneg hs.1 hs.2
    nlinarith
  unfold ip
  have hA : (chart (1/2)).1 = (3/5:ℝ) := by norm_num [chart]
  have hB : (chart (1/2)).2 = (4/5:ℝ) := by norm_num [chart]
  rw [hA,hB]
  nlinarith [hs.2]

theorem exact_midpoint {q : ℕ} (a : ℝ) (ha : 0 < a) (t : Fin q → ℝ)
    (ht0 : ∀ j, 0≤t j) (ht1 : ∀ j,t j≤1) :
    ratioEstimate (productVec (fun _j : Fin q => chart (1/2)))
      (spike a (fun j => chart (t j)) (productVec (fun _j : Fin q => chart (1/2)))) = a := by
  apply exact_ratio a ha _ (fun _ => unit_chart _) _
  rw [dot_productVec]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le
    (local_midpoint_overlap (t j) (ht0 j) (ht1 j)))

theorem noisy_score_error {q : ℕ} (a rho : ℝ) (ha : 0 < a) (hr : 0≤rho)
    (u : Fin q → Plane) (x y : Tensor q) (hx : normSq x = 1)
    (hnoise : normSq (y-spike a u x) ≤ (rho*a)^2) :
    |dotT x y - (a * dotT (productVec u) x ^ 2)| ≤ rho*a := by
  let e := y-spike a u x
  have he : y = spike a u x + e := by unfold e; abel
  have hcs := abs_dotT_le x e 1 (rho*a) (by norm_num) (by positivity) (by simp [hx]) hnoise
  calc
    _ = |dotT x e| := by rw [← spike_score, he, dotT_add_right, add_sub_cancel_left]
    _ ≤ _ := by simpa using hcs

theorem robust_ratio {q : ℕ} (a rho : ℝ) (ha : 0<a) (hr : 0<rho) (hr1 : rho≤1)
    (u : Fin q → Plane) (hu : ∀ j, Unit (u j))
    (x y : Tensor q) (hx : normSq x = 1)
    (hnoise : normSq (y-spike a u x) ≤ (rho*a)^2)
    (hgood : 16*rho*a ≤ dotT x y) :
    |ratioEstimate x y - a| ≤ a/4 := by
  let y₀ := spike a u x
  let e := y-y₀
  have he : y = y₀+e := by unfold e; abel
  have hu' := norm_productVec u hu
  have hcs0 : dotT (productVec u) x ^ 2 ≤ 1 := by simpa [hu',hx] using cs_sq (productVec u) x
  have h0 : normSq y₀ ≤ a^2 := by
    unfold y₀
    rw [spike_norm a u hu]
    exact mul_le_of_le_one_right (sq_nonneg a) hcs0
  have hcs1 := abs_dotT_le y₀ e a (rho*a) ha.le (by positivity) h0 hnoise
  have hy : |normSq y - normSq y₀| ≤ 3*rho*a^2 := by
    have he0 : 0 ≤ normSq e := Finset.sum_nonneg fun i _ => mul_self_nonneg (e i)
    have he1 : normSq e ≤ (rho*a)^2 := hnoise
    have hrpow := mul_le_of_le_one_right (by positivity : 0≤rho) hr1
    have ha2 := mul_le_mul_of_nonneg_right hrpow (sq_nonneg a)
    have hle := abs_le.mp hcs1
    rw [he, normSq_add]
    apply abs_le.mpr
    constructor <;> nlinarith
  have hd := noisy_score_error a rho ha hr.le u x y hx hnoise
  have hden : 0<dotT x y := (by positivity : 0<16*rho*a).trans_le hgood
  have htrue : normSq y₀ = a * (a * dotT (productVec u) x ^ 2) := by
    unfold y₀
    rw [spike_norm a u hu]
    ring
  have err : |normSq y - a*dotT x y| ≤ 4*rho*a^2 := by
    have h1 := abs_le.mp hy
    have h2 := abs_le.mp hd
    have hb1 := mul_le_mul_of_nonneg_left h2.1 ha.le
    have hb2 := mul_le_mul_of_nonneg_left h2.2 ha.le
    apply abs_le.mpr
    rw [htrue] at h1
    constructor <;> nlinarith
  unfold ratioEstimate
  rw [div_sub' hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
  exact (show |normSq y - dotT x y*a| ≤ 4*rho*a^2 from by simpa [mul_comm (dotT x y) a] using err).trans (by have hh := mul_le_mul_of_nonneg_right hgood (show 0≤a/4 by positivity); nlinarith)

#print axioms exact_midpoint
#print axioms robust_ratio
end NoisyProduct
