import Jitter
import Breakpoint

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer

def knownCost (B : ℕ) (a : ℕ → ℝ) := ∑ i ∈ range B, (i:ℝ)*a (i+1)
def mixedExpected (a b z : ℝ) := a*probability b z+minJitter b z

def blockCost (B U : ℕ) (a y b : ℕ → ℝ) : ℝ :=
  knownCost B a +
    ∑ j ∈ range U, ∑ i ∈ range B, mixedExpected (a (i+1)) (b (j+1)) (breakpoint B y (i+1))

lemma known_error_one_sided {B : ℕ} (a b : ℕ → ℝ) :
    knownCost B a ≤ knownCost B b + (B:ℝ)*absRank B a b := by
  unfold knownCost absRank
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  have h' : (i : ℝ) ≤ B := by exact_mod_cast h.le
  have hi' : 0 ≤ (i:ℝ) := by positivity
  have hu := mul_le_mul_of_nonneg_left (le_abs_self (a (i+1)-b (i+1))) hi'
  have hv := mul_le_mul_of_nonneg_right h' (abs_nonneg (a (i+1)-b (i+1)))
  linarith

lemma actual_virtual_pair {a y b z : ℝ} (hz : 0 ≤ z) :
    mixedExpected a b z ≤ mixedExpected y b z + |a-y| := by
  unfold mixedExpected
  rw [probability_eq hz]
  have h := cdf_bounds b z
  have hu := mul_le_mul_of_nonneg_right (le_abs_self (a-y)) h.1
  have hv := mul_le_mul_of_nonneg_left h.2 (abs_nonneg (a-y))
  linarith [show (a-y)*jitterCDF b z = a*jitterCDF b z-y*jitterCDF b z by ring]

lemma actual_virtual {B U : ℕ} (a y b : ℕ → ℝ) (hy : ∀ i, 0 ≤ y i) :
    blockCost B U a y b ≤ blockCost B U y y b + ((B:ℝ)+U)*absRank B a y := by
  have hm (j : ℕ) :
      (∑ i ∈ range B, mixedExpected (a (i+1)) (b (j+1)) (breakpoint B y (i+1))) ≤
        (∑ i ∈ range B, mixedExpected (y (i+1)) (b (j+1)) (breakpoint B y (i+1))) +
          absRank B a y := by
    unfold absRank
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact actual_virtual_pair ((by linarith [hy (i+1)] : 0 ≤ y (i+1)/400).trans
      (breakpoint_floor B y (i+1)))
  have h := sum_le_sum (fun j (_ : j ∈ range U) => hm j)
  rw [sum_add_distrib] at h
  simp [nsmul_eq_mul] at h
  unfold blockCost
  linarith [known_error_one_sided (B := B) a y,
    show ((B:ℝ)+U)*absRank B a y = (B:ℝ)*absRank B a y + (U:ℝ)*absRank B a y by ring]

lemma virtual_true {B U : ℕ} (y t b : ℕ → ℝ)
    (hy : ∀ i, 0 ≤ y i) (ht : ∀ i, 0 ≤ t i) (hb : ∀ j, 0 ≤ b j) :
    blockCost B U y y b ≤ blockCost B U t t b + ((B:ℝ)+20455*(U:ℝ))*absRank B y t := by
  let C : ℝ := 20400+51/50
  have hm (j : ℕ) :
      (∑ i ∈ range B, mixedExpected (y (i+1)) (b (j+1)) (breakpoint B y (i+1))) ≤
        (∑ i ∈ range B, mixedExpected (t (i+1)) (b (j+1)) (breakpoint B t (i+1))) +
          20455*absRank B y t := by
    have hh (i : ℕ) :
        mixedExpected (y (i+1)) (b (j+1)) (breakpoint B y (i+1)) ≤
          mixedExpected (t (i+1)) (b (j+1)) (breakpoint B t (i+1)) +
          |y (i+1)-t (i+1)|+C*|breakpoint B y (i+1)-breakpoint B t (i+1)| := by
      have h := pair_jitter_lip (hb (j+1)) (hy (i+1)) (ht (i+1))
        (breakpoint_floor B y (i+1)) (breakpoint_floor B t (i+1))
      unfold mixedExpected
      have he := le_abs_self ((y (i+1)*probability (b (j+1)) (breakpoint B y (i+1))+
          minJitter (b (j+1)) (breakpoint B y (i+1))) -
        (t (i+1)*probability (b (j+1)) (breakpoint B t (i+1))+
          minJitter (b (j+1)) (breakpoint B t (i+1))))
      dsimp [C]
      linarith
    have hp := sum_le_sum (fun i (_ : i ∈ range B) => hh i)
    simp only [sum_add_distrib, ← mul_sum] at hp
    have hi := mul_le_mul_of_nonneg_left (breakpoint_error (B := B) y t) (by norm_num [C] : 0≤C)
    have hj : 0 ≤ absRank B y t := sum_nonneg (fun _ _ => abs_nonneg _)
    have he : C*((401/400)*absRank B y t) ≤ 20454*absRank B y t := by
      dsimp [C]
      linarith
    unfold absRank at *
    refine hp.trans ?_
    calc
      _ ≤ _ + 20454 * ∑ i ∈ range B, |y (i+1)-t (i+1)| :=
        add_le_add_left (hi.trans he) _
      _ = _ := by ring
  have h := sum_le_sum (fun j (_ : j ∈ range U) => hm j)
  rw [sum_add_distrib] at h
  simp [nsmul_eq_mul] at h
  unfold blockCost
  linarith [known_error_one_sided (B := B) y t,
    show ((B:ℝ)+20455*(U:ℝ))*absRank B y t =
      (B:ℝ)*absRank B y t + (U:ℝ)*(20455*absRank B y t) by ring]

theorem robust_in_error {B U : ℕ} (a y t b : ℕ → ℝ)
    (hy : ∀ i, 0 ≤ y i) (ht : ∀ i, 0 ≤ t i) (hb : ∀ j, 0 ≤ b j)
    (hsort : absRank B y t ≤ absRank B a y) :
    blockCost B U a y b ≤
      blockCost B U t t b + (20500*((B:ℝ)+U))*absRank B a y := by
  have he : 0 ≤ absRank B a y := sum_nonneg (fun _ _ => abs_nonneg _)
  have hr := mul_le_mul_of_nonneg_left hsort (by positivity : 0≤((B:ℝ)+20455*(U:ℝ)))
  have hx : ((B:ℝ)+U)*absRank B a y + ((B:ℝ)+20455*(U:ℝ))*absRank B a y ≤
      (20500*((B:ℝ)+U))*absRank B a y := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ he
    linarith [show (B:ℝ)≥0 by positivity,show (U:ℝ)≥0 by positivity]
  linarith [actual_virtual (B := B) (U := U) a y b hy,
    virtual_true (B := B) (U := U) y t b hy ht hb]

#print axioms robust_in_error
end RankTransfer
