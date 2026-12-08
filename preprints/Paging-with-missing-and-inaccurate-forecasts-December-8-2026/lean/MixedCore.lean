import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MixedPaging

/-- Probability of ever reaching threshold `L` in the next `n` trials,
including the starting point. Multipliers are a on failure, a/2 on success. -/
noncomputable def cross (p a L : ℚ) : ℕ → ℚ → ℚ
  | 0, m => if L ≤ m then 1 else 0
  | n+1, m => if L ≤ m then 1 else
      (1-p) * cross p a L n (m*a) + p * cross p a L n (m*a/2)

theorem coin_factor (p : ℚ) : (1-p)*(1+p/2) + p*((1+p/2)/2) ≤ 1 := by
  nlinarith [sq_nonneg p]

/-- Finite maximal inequality, without conditioning on a corruption choice. -/
theorem threshold_probability (p a L : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (hf : (1-p)*a+p*(a/2) ≤ 1)
    (n : ℕ) (m : ℚ) (hm : 0 ≤ m) :
    L * cross p a L n m ≤ m := by
  induction n generalizing m with
  | zero =>
    unfold cross
    split <;> simp_all
  | succ n ih =>
    unfold cross
    split
    · simpa using ‹L ≤ m›
    · have h1 := mul_le_mul_of_nonneg_left (ih (m*a) (mul_nonneg hm ha)) (sub_nonneg.mpr hp')
      have h2 := mul_le_mul_of_nonneg_left (ih (m*a/2) (div_nonneg (mul_nonneg hm ha) (by norm_num))) hp
      calc
        _ = (1-p)*(L*cross p a L n (m*a)) + p*(L*cross p a L n (m*a/2)) := by ring
        _ ≤ (1-p)*(m*a)+p*(m*a/2) := add_le_add h1 h2
        _ = m*((1-p)*a+p*(a/2)) := by ring
        _ ≤ m*1 := mul_le_mul_of_nonneg_left hf hm
        _ = m := by ring

theorem bernoulli_threshold (p L : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    L * cross p (1+p/2) L n 1 ≤ 1 :=
  threshold_probability p (1+p/2) L hp hp' (by linarith) (coin_factor p) n 1 (by norm_num)

/-- An available good late hint prevents an early greedy return from
passing its tolerance check. This applies to timestamps after masking. -/
theorem early_greedy_is_wrong (r s w h good : ℤ)
    (hlt : r < s-2*w) (hg : s-w ≤ good) (hmax : good ≤ h) :
    w < h-r := by omega

/-- A set of c good suffix pages cannot all be missing when there
are fewer than c holes among that suffix. -/
theorem surviving_candidate {P : Type} [DecidableEq P] (good holes : Finset P)
    (h : holes.card < good.card) : ∃ p ∈ good, p ∉ holes := by
  by_contra! hn
  exact (not_le_of_gt h) (Finset.card_le_card hn)

theorem deficit_controls_prefix (p T c e D : ℚ)
    (hp : 0 < p) (hdeficit : p*(T-1)/2 - (c+e) ≤ D) :
    T ≤ 1 + 2*(c+e+D)/p := by
  exact (show T ≤ 1 + 2*(c+e+D)/p by
    have h : T - 1 ≤ 2*(c+e+D)/p := (le_div_iff₀ hp).2 (by nlinarith)
    linarith)

/-- In a high band, missing candidates cannot erase more than half
the late half. At least one quarter of all choices shrink the rank. -/
theorem quarter_good (c m late absent available : ℕ)
    (hband : 4*c ≤ m) (hhalf : m ≤ 2*late) (hab : absent ≤ c)
    (hav : available ≤ m) :
    available ≤ 4*(late-absent) := by omega

/-- Two additive charged costs: ordinary bad predictions and the entire
extra allowance for quota-capped chains. -/
theorem capped_cost (e capped quota perCap : ℕ)
    (hc : capped*quota ≤ e) (hp : perCap ≤ 4*quota) :
    e+capped*perCap ≤ 5*e := by
  have h := Nat.mul_le_mul_left capped hp
  nlinarith only [h, hc]

/-- Purely rational block step for the dyadic deficit. -/
theorem geometric_block (p : ℚ) (hp : 0 ≤ p) (n : ℕ)
    (hn : 2 ≤ (n : ℚ)*p) : 2 ≤ (1+p/2)^n := by
  have aux : ∀ j : ℕ, 1+(j : ℚ)*(p/2) ≤ (1+p/2)^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+p/2 by linarith)
      have h' := mul_nonneg (Nat.cast_nonneg (α := ℚ) j) (sq_nonneg p)
      nlinarith only [h, h']
  have := aux n
  linarith

#print axioms bernoulli_threshold
#print axioms quarter_good
#print axioms capped_cost
#print axioms geometric_block
#print axioms early_greedy_is_wrong
#print axioms surviving_candidate
#print axioms deficit_controls_prefix
end MixedPaging
