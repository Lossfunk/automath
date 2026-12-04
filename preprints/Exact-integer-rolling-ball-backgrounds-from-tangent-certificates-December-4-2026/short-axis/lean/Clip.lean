import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Order.Monotone.Basic

namespace Clip
def index (n x : ℤ) : Prop := 0 ≤ x ∧ x < n

theorem displacement (n p d : ℤ) (hp : index n p) (hd : index n (p+d)) :
    |d| ≤ n-1 := by
  unfold index at hp hd
  rw [abs_le]
  omega

def eligible {D : Type*} (n p q : D → ℤ) (r : ℤ) (shape : (D → ℤ) → Prop) : Prop :=
  shape q ∧ (∀ k, index (n k) (p k + q k)) ∧ (∀ k, |q k| ≤ r)

def clipped {D : Type*} (n p q : D → ℤ) (r : ℤ) (shape : (D → ℤ) → Prop) : Prop :=
  shape q ∧ (∀ k, index (n k) (p k + q k)) ∧ (∀ k, |q k| ≤ min r (n k-1))

theorem no_candidate_lost {D : Type*} (n p q : D → ℤ) (r : ℤ)
    (shape : (D → ℤ) → Prop) (hp : ∀ k, index (n k) (p k)) :
    eligible n p q r shape ↔ clipped n p q r shape := by
  constructor
  · rintro ⟨S,hq,hr⟩
    exact ⟨S,hq,fun k => le_min (hr k) (displacement _ _ _ (hp k) (hq k))⟩
  · rintro ⟨S,hq,hr⟩
    exact ⟨S,hq,fun k => (hr k).trans (min_le_left _ _)⟩

theorem feasible_costs {D A : Type*} (n p : D → ℤ) (r : ℤ)
    (shape : (D → ℤ) → Prop) (hp : ∀ k, index (n k) (p k))
    (value : (D → ℤ) → A) (z : A) :
    (∃ q, eligible n p q r shape ∧ value q = z) ↔
      (∃ q, clipped n p q r shape ∧ value q = z) := by
  simp only [no_candidate_lost n p _ r shape hp]

theorem same_lower_bounds {D A : Type*} [LE A] (n p : D → ℤ) (r : ℤ)
    (shape : (D → ℤ) → Prop) (hp : ∀ k, index (n k) (p k))
    (value : (D → ℤ) → A) (z : A) :
    (∀ q, eligible n p q r shape → z ≤ value q) ↔
      (∀ q, clipped n p q r shape → z ≤ value q) := by
  simp only [no_candidate_lost n p _ r shape hp]

/-- An axis offset with enough penalty cannot beat the center. -/
theorem contrast_prune {A : Type*} [Preorder A] (penalty : ℕ → A) (plus : A → A → A)
    (hp : Monotone penalty) (hm : ∀ {a b c d}, a ≤ b → c ≤ d → plus a c ≤ plus b d)
    (d0 d : ℕ) (lo v hi center : A)
    (hd : d0 ≤ d) (hlo : lo ≤ v) (hhi : center ≤ hi)
    (hcut : hi < plus lo (penalty d0)) : center < plus v (penalty d) :=
  lt_of_lt_of_le (lt_of_le_of_lt hhi hcut) (hm hlo (hp hd))

theorem drop_dominated {I A : Type*} [LinearOrder A] (cost : I → A) (center : I)
    (keep : I → Prop) (hc : keep center)
    (h : ∀ j, ¬ keep j → cost center < cost j) (z : A) :
    (∃ best, cost best = z ∧ ∀ other, cost best ≤ cost other) ↔
    (∃ best, keep best ∧ cost best = z ∧ ∀ other, keep other → cost best ≤ cost other) := by
  classical
  constructor
  · rintro ⟨b, hb, hbest⟩
    have hk : keep b := by_contra fun he => (not_lt_of_ge (hbest center)) (h b he)
    exact ⟨b,hk,hb,fun j _ => hbest j⟩
  · rintro ⟨b,hb,e,hm⟩
    refine ⟨b,e,fun j => ?_⟩
    by_cases hj : keep j
    · exact hm j hj
    · exact (hm center hc).trans (h j hj).le

#print axioms no_candidate_lost
#print axioms feasible_costs
#print axioms same_lower_bounds
#print axioms contrast_prune
#print axioms drop_dominated
end Clip
