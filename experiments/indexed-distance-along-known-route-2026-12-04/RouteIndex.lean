import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RouteIndex

def gap (lo hi p : ℝ) : ℝ := max 0 (max (lo - p) (p - hi))

theorem gap_nonneg (lo hi p : ℝ) : 0 ≤ gap lo hi p := le_max_left _ _

theorem gap_le_abs (lo hi p x : ℝ) (hl : lo ≤ x) (hh : x ≤ hi) :
    gap lo hi p ≤ |x-p| := by
  apply max_le (abs_nonneg _)
  exact max_le (le_trans (sub_le_sub_right hl p) (le_abs_self _))
    (le_trans (by linarith) (neg_le_abs (x-p)))

theorem gap_sq_le (lo hi p x : ℝ) (hl : lo ≤ x) (hh : x ≤ hi) :
    gap lo hi p ^ 2 ≤ (x-p)^2 := by
  have h := gap_le_abs lo hi p x hl hh
  have hn := gap_nonneg lo hi p
  have hm := mul_self_le_mul_self hn h
  simpa [pow_two, ← pow_two, sq_abs] using hm

theorem between (a b t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    min a b ≤ (1-t)*a+t*b ∧ (1-t)*a+t*b ≤ max a b := by
  have h0 : 0 ≤ (1-t) := by linarith
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (min_le_left a b) h0
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right a b) ht
    linarith
  · have h₁ := mul_le_mul_of_nonneg_left (le_max_left a b) h0
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right a b) ht
    linarith

/-- The squared distance to a segment's box is a lower bound on the distance
    to every point of the segment. -/
theorem box_lower_bound (ax ay bx bY px py t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    gap (min ax bx) (max ax bx) px ^ 2 + gap (min ay bY) (max ay bY) py ^ 2
      ≤ (((1-t)*ax+t*bx)-px)^2 + (((1-t)*ay+t*bY)-py)^2 := by
  obtain ⟨h₁,h₂⟩ := between ax bx t ht ht'
  obtain ⟨h₃,h₄⟩ := between ay bY t ht ht'
  exact add_le_add (gap_sq_le _ _ _ _ h₁ h₂) (gap_sq_le _ _ _ _ h₃ h₄)

/-- For the scalar normalized dot product r, the nearest feasible t is its
    clamp to the unit interval. -/
theorem clamp_square (r t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (max 0 (min 1 r) - r)^2 ≤ (t-r)^2 := by
  by_cases h₀ : r ≤ 0
  · rw [min_eq_right (le_trans h₀ (by norm_num)), max_eq_left h₀]
    nlinarith [mul_nonneg ht (show 0 ≤ t - 2*r by linarith)]
  · by_cases h₁ : r ≤ 1
    · rw [min_eq_right h₁, max_eq_right (by linarith), sub_self]
      simpa using sq_nonneg (t-r)
    · rw [min_eq_left (by linarith : 1 ≤ r), max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
      nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 2*r-1-t by linarith)]

/-- Squared Euclidean distance to an affine segment coordinate. -/
def score (ux uy dx dy t : ℝ) : ℝ := (ux-t*dx)^2 + (uy-t*dy)^2

/-- Completing the square shows that clamped projection minimizes score.
If dx and dy vanish, score is constant and the segment length is zero. -/
theorem clamped_projection (ux uy dx dy r t : ℝ)
    (hr : r*(dx^2+dy^2)=ux*dx+uy*dy)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    score ux uy dx dy (max 0 (min 1 r)) ≤ score ux uy dx dy t := by
  let c := max 0 (min 1 r)
  have h : (c-r)^2 ≤ (t-r)^2 := clamp_square r t ht ht'
  have hn : 0 ≤ dx^2+dy^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_left h hn
  have eq : score ux uy dx dy t - score ux uy dx dy c =
      (dx^2+dy^2)*((t-r)^2-(c-r)^2) := by
    unfold score
    calc
      _ = (dx^2+dy^2)*((t-r)^2-(c-r)^2) +
          2*(t-c)*(r*(dx^2+dy^2)-(ux*dx+uy*dy)) := by ring
      _ = _ := by rw [hr, sub_self, mul_zero, add_zero]
  change score ux uy dx dy c ≤ score ux uy dx dy t
  nlinarith only [eq, hb]

def Best (s : Finset ℕ) (d : ℕ → ℝ) (i : ℕ) : Prop :=
  i ∈ s ∧ ∀ j ∈ s, d i ≤ d j ∧ (d i = d j → i ≤ j)

/-- Discard only candidates whose lower bounds are strictly worse, or
    tied candidates whose original route indices cannot beat the incumbent. -/
theorem prune_preserves_first
    (s keep : Finset ℕ) (d box : ℕ → ℝ) (i : ℕ)
    (sub : keep ⊆ s) (inside : i ∈ keep)
    (lb : ∀ j ∈ s, box j ≤ d j)
    (discard : ∀ j ∈ s, j ∉ keep →
       d i < box j ∨ (d i = box j ∧ i ≤ j))
    (h : Best keep d i) :
    Best s d i := by
  refine ⟨sub inside, ?_⟩
  intro j hj
  by_cases hk : j ∈ keep
  · exact h.2 j hk
  · rcases discard j hj hk with hlt | ⟨he,hi⟩
    · have hne := lt_of_lt_of_le hlt (lb j hj)
      exact ⟨hne.le, fun he' => (hne.ne he').elim⟩
    · exact ⟨he ▸ lb j hj, fun _ => hi⟩

theorem best_unique (s : Finset ℕ) (d : ℕ → ℝ)
    (i j : ℕ) (hi : Best s d i) (hj : Best s d j) : i = j := by
  obtain ⟨hij,ti⟩ := hi.2 j hj.1
  obtain ⟨hji,tj⟩ := hj.2 i hi.1
  have he := le_antisymm hij hji
  exact le_antisymm (ti he) (tj he.symm)

/-- Enumerated R-tree ties, reduced by earliest position, give the identical
    route index as a strict scan of the whole line. -/
theorem nearest_ties_preserve_first
    (s ties : Finset ℕ) (d : ℕ → ℝ) (i j : ℕ)
    (scan : Best s d i) (incl : ties ⊆ s)
    (complete : ∀ k ∈ s, d k = d i → k ∈ ties)
    (pick : j ∈ ties) (earliest : ∀ k ∈ ties, j ≤ k)
    (distance : d j = d i) : j = i := by
  exact le_antisymm (earliest i (complete i scan.1 rfl))
    ((scan.2 j (incl pick)).2 distance.symm)

#print axioms box_lower_bound
#print axioms clamp_square
#print axioms clamped_projection
#print axioms prune_preserves_first
#print axioms nearest_ties_preserve_first
end RouteIndex
