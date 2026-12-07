import Lean

/-- A strictly greater value and its predecessor certify the first crossing
    of a threshold in a nondecreasing sequence. -/
theorem crossing_certificate (x : Nat → Int) (q : Int) (i : Nat)
    (mono : ∀ a b, a ≤ b → x a ≤ x b)
    (hi : q < x i)
    (previous : ∀ p, p + 1 = i → x p ≤ q) :
    q < x i ∧ ∀ j, j < i → x j ≤ q := by
  refine ⟨hi, ?_⟩
  intro j hj
  have h : i - 1 + 1 = i := by omega
  have hj' : j ≤ i - 1 := by omega
  exact Int.le_trans (mono j (i-1) hj') (previous (i-1) h)

theorem first_crossing_unique (x : Nat → Int) (q : Int) (a b : Nat)
    (ha : q < x a ∧ ∀ j, j < a → x j ≤ q)
    (hb : q < x b ∧ ∀ j, j < b → x j ≤ q) : a = b := by
  by_cases h : a < b
  · have hh := hb.2 a h
    omega
  · by_cases h' : b < a
    · have hh := ha.2 b h'
      omega
    · omega

theorem after_last_exists (largestKnot lastSample q : Int)
    (h : q ≤ largestKnot) (hy : largestKnot < lastSample) :
    q < lastSample := by omega

#print axioms crossing_certificate
#print axioms first_crossing_unique
#print axioms after_last_exists
