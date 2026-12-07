import Lean

structure Point where
  x : Int
  y : Int
  z : Int
deriving DecidableEq

def Dominates (a b : Point) : Prop :=
  a.x ≤ b.x ∧ a.y ≤ b.y ∧ a.z ≤ b.z ∧ a ≠ b

def LexEarlier (a b : Point) : Prop :=
  a.x < b.x ∨ (a.x = b.x ∧ a.y < b.y) ∨
    (a.x = b.x ∧ a.y = b.y ∧ a.z < b.z)

theorem dominant_precedes (a b : Point) (h : Dominates a b) :
    LexEarlier a b := by
  obtain ⟨ax,ay,az⟩ := a
  obtain ⟨bx,by_,bz⟩ := b
  obtain ⟨hx,hy,hz,hn⟩ := h
  simp [LexEarlier]
  change ax ≤ bx at hx
  change ay ≤ by_ at hy
  change az ≤ bz at hz
  by_cases h : ax < bx
  · exact Or.inl h
  · apply Or.inr
    have ex : ax = bx := by omega
    by_cases hy' : ay < by_
    · exact Or.inl ⟨ex,hy'⟩
    · apply Or.inr
      have ey : ay = by_ := by omega
      have ez : az ≠ bz := by
        intro eh
        apply hn
        subst bx; subst by_; subst bz
        rfl
      exact ⟨ex,ey,by omega⟩

theorem cross_half_candidate (a b : Point) (earlier : LexEarlier a b) :
    Dominates a b ↔ a.y ≤ b.y ∧ a.z ≤ b.z := by
  constructor
  · intro h; exact ⟨h.2.1,h.2.2.1⟩
  · intro h
    rcases earlier with e | e | e
    · exact ⟨Int.le_of_lt e,h.1,h.2,fun he => by subst b; omega⟩
    · exact ⟨(by omega),h.1,h.2,fun he => by subst b; omega⟩
    · exact ⟨(by omega),h.1,h.2,fun he => by subst b; omega⟩

theorem duplicate_predecessors (a b p : Point) (same : a = b) :
    Dominates p a ↔ Dominates p b := by subst b; exact Iff.rfl

def best : List Nat → Nat
  | [] => 0
  | x::xs => max x (best xs)

theorem best_split (left right : List Nat) :
    best (left ++ right) = max (best left) (best right) := by
  induction left with
  | nil => simp [best]
  | cons h t ih =>
    change max h (best (t ++ right)) = max (max h (best t)) (best right)
    rw [ih]
    omega

theorem best_bound (p : List Nat) (k : Nat) :
    best p ≤ k ↔ ∀ r ∈ p, r ≤ k := by
  induction p with
  | nil => simp [best]
  | cons h t ih =>
    simp only [best, List.mem_cons]
    constructor
    · intro hp r hr
      rcases hr with hr | hr
      · subst r; omega
      · have ht : best t ≤ k := by omega
        exact (ih.mp ht) r hr
    · intro hp
      have hh := hp h (Or.inl rfl)
      have ht := ih.mpr (fun r hr => hp r (Or.inr hr))
      omega

/-- A point is peeled by round k+1 exactly when all strict predecessors
    have been peeled by round k (the empty predecessor set starts at round 1). -/
theorem peeling_step (xs : List Nat) (k : Nat) :
    best xs + 1 ≤ k + 1 ↔ ∀ r ∈ xs, r ≤ k := by
  have h : best xs + 1 ≤ k + 1 ↔ best xs ≤ k := by omega
  rw [h,best_bound]

#print axioms dominant_precedes
#print axioms cross_half_candidate
#print axioms duplicate_predecessors
#print axioms best_split
#print axioms best_bound
#print axioms peeling_step

/-- Removing k fronts turns all earlier ranks into zero and subtracts k
    from the remaining predecessor ranks. Zeros do not alter a maximum. -/
theorem best_after_peeling (xs : List Nat) (k : Nat) :
    best (xs.map (fun r => r - k)) = best xs - k := by
  induction xs with
  | nil => simp [best]
  | cons h t ih =>
    simp only [List.map_cons,best]
    rw [ih]
    omega

theorem offset_after_peeling (xs : List Nat) (k : Nat) (h : k ≤ best xs) :
    k + (best (xs.map (fun r => r - k)) + 1) = best xs + 1 := by
  rw [best_after_peeling]
  omega

#print axioms best_after_peeling
#print axioms offset_after_peeling
