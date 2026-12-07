import Lean

-- Lexicographic minimum with a fixed, strict-first tie order.
def Wins (s : Nat → Nat) (k : Nat) : Prop :=
  (∀ j, s k ≤ s j) ∧ (∀ j, j < k → s k < s j)

theorem winner_survives (s t : Nat → Nat) (k : Nat)
    (win : Wins s k) (increase : ∀ j, s j ≤ t j) (keep : t k = s k) :
    Wins t k := by
  constructor
  · intro j
    rw [keep]
    exact Nat.le_trans (win.1 j) (increase j)
  · intro j h
    rw [keep]
    exact Nat.lt_of_lt_of_le (win.2 j h) (increase j)

-- Ordered scores abstract the machine's finite non-NaN values.
-- Monotone extension ensures restricting predecessor paths cannot lower a score.
theorem restricted_predecessor (extend : Nat → Nat → Nat)
    (mon : ∀ j x y, x ≤ y → extend j x ≤ extend j y)
    (full restricted : Nat → Nat) (k : Nat)
    (win : Wins (fun j => extend j (full j)) k)
    (inc : ∀ j, full j ≤ restricted j)
    (keep : restricted k = full k) :
    Wins (fun j => extend j (restricted j)) k := by
  apply winner_survives _ _ k win
  · exact fun j => mon j _ _ (inc j)
  · rw [keep]

-- An entire chosen trace is stable if, at each visited node, restriction
-- preserves its chosen candidate and never improves any other candidate.
theorem trace_survives {V : Type} (full restricted : V → Nat → Nat)
    (chosen : V → Nat) (path : List V)
    (orig : ∀ v ∈ path, Wins (full v) (chosen v))
    (inc : ∀ v ∈ path, ∀ j, full v j ≤ restricted v j)
    (keep : ∀ v ∈ path, restricted v (chosen v) = full v (chosen v)) :
    ∀ v ∈ path, Wins (restricted v) (chosen v) := by
  intro v hv
  exact winner_survives _ _ _ (orig v hv) (inc v hv) (keep v hv)

-- No two distinct predecessor indices can obey strict-first optimality.
theorem wins_unique (s : Nat → Nat) (a b : Nat)
    (A : Wins s a) (B : Wins s b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact False.elim (Nat.not_lt_of_ge (A.1 b) (B.2 a h))
  · exact h
  · exact False.elim (Nat.not_lt_of_ge (B.1 a) (A.2 b h))

#print axioms winner_survives
#print axioms restricted_predecessor
#print axioms trace_survives
#print axioms wins_unique
