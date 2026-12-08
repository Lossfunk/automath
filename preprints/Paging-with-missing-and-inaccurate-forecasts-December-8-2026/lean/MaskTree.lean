import MixedCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
open Finset
noncomputable section
namespace MixedPaging

def maskAvg (p : ℚ) : ℕ → (List Bool → ℚ) → ℚ
  | 0, f => f []
  | n+1, f => (1-p)*maskAvg p n (fun xs=>f (false::xs))
      + p*maskAvg p n (fun xs=>f (true::xs))

lemma maskAvg_constant (p x : ℚ) (n : ℕ) :
    maskAvg p n (fun _=>x)=x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [maskAvg,ih]; ring

lemma maskAvg_mono (p : ℚ) (hp : 0≤p) (hp1 : p≤1) (n : ℕ)
    (f g : List Bool → ℚ)
    (h : ∀ xs, xs.length=n → f xs≤g xs) :
    maskAvg p n f≤maskAvg p n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [maskAvg]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (ih _ _ (fun xs hx=>h _ (by simpa))) (by linarith)
    · exact mul_le_mul_of_nonneg_left (ih _ _ (fun xs hx=>h _ (by simpa))) hp

lemma maskAvg_sum (p : ℚ) (n : ℕ) {A : Type} (S : Finset A) (f : A → List Bool → ℚ) :
    maskAvg p n (fun xs=> ∑ j∈S, f j xs) = ∑ j∈S, maskAvg p n (f j) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [maskAvg] at *
    rw [ih (fun j xs=>f j (false::xs)), ih (fun j xs=>f j (true::xs)), sum_add_distrib,
      ←mul_sum, ←mul_sum]

def peak (a : ℚ) (m : ℚ) : List Bool → ℚ
  | [] => m
  | h::xs => max m (peak a (if h then m*a/2 else m*a) xs)

lemma cross_is_indicator (p a L : ℚ) (n : ℕ) (m : ℚ) :
    cross p a L n m = maskAvg p n (fun xs=>if L ≤ peak a m xs then 1 else 0) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    unfold cross
    by_cases hm : L≤m
    · simp [hm,maskAvg,peak,le_max_iff,maskAvg_constant]
    · simp only [if_neg hm, maskAvg,peak,le_max_iff,hm,false_or,if_false,if_true,Bool.false_eq_true,ih]

lemma dyadic_tail (p : ℚ) (hp : 0≤p) (hp1 : p≤1) (n j : ℕ) :
  maskAvg p n (fun xs => if (2:ℚ)^j≤peak (1+p/2) 1 xs then 1 else 0) ≤ 1/(2:ℚ)^j := by
  apply (le_div_iff₀ (by positivity : 0<(2:ℚ)^j)).2
  rw [← cross_is_indicator,mul_comm]
  exact bernoulli_threshold p ((2:ℚ)^j) hp hp1 n


/-- Number of dyadic thresholds crossed, capped at the number of trials.
Not a function of which present predictions are corrupted. -/
def deficit (p : ℚ) (n : ℕ) (xs : List Bool) : ℕ :=
  ((range n).filter (fun j => (2:ℚ)^(j+1) ≤ peak (1+p/2) 1 xs)).card

lemma geometric_sum_le (n : ℕ) : (∑ j∈range n, (1:ℚ)/2^(j+1)) ≤ 1 := by
  have h : (∑ j∈range n, (1:ℚ)/2^(j+1)) + 1/(2:ℚ)^n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      rw [show (2:ℚ)^(n+1) = (2:ℚ)^n*2 by rw [pow_succ]]
      have h0 : (2:ℚ)^n ≠0 := by positivity
      field_simp at ih ⊢
      linarith
  have hh : (0:ℚ)≤1/(2:ℚ)^n := div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  linarith

theorem expected_deficit (p : ℚ) (hp : 0≤p) (hp1 : p≤1) (n : ℕ) :
    maskAvg p n (fun xs=>(deficit p n xs:ℚ)) ≤ 1 := by
  have h : (fun xs=>(deficit p n xs:ℚ)) =
      (fun xs=> ∑ j∈range n, if (2:ℚ)^(j+1)≤peak (1+p/2) 1 xs then (1:ℚ) else 0) := by
    funext xs
    unfold deficit
    rw [← sum_filter]
    simp
  rw [h,maskAvg_sum]
  exact (sum_le_sum (fun j _ => dyadic_tail p hp hp1 n (j+1))).trans (geometric_sum_le n)

theorem deficit_if_cross (p : ℚ) (n j : ℕ) (xs : List Bool) (hjn : j≤n)
    (h : (2:ℚ)^j ≤ peak (1+p/2) 1 xs) :
    j ≤ deficit p n xs := by
  unfold deficit
  have hsub : range j ⊆ (range n).filter (fun i => (2:ℚ)^(i+1) ≤ peak (1+p/2) 1 xs) := by
    intro i hi
    have hh := mem_range.mp hi
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (hh.trans_le hjn),?_⟩
    exact (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega)).trans h
  simpa using card_le_card hsub

#print axioms expected_deficit
#print axioms deficit_if_cross
#print axioms dyadic_tail
end MixedPaging
