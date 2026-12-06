import Mathlib.Tactic.Ring

/-- Total weight across unordered pairs, with prevalence numerator n_i+n_j. -/
def pairMass : List Int → Int
  | [] => 0
  | h :: t => (t.map (h + ·)).sum + pairMass t

theorem shifted_sum (a : Int) (xs : List Int) :
    (xs.map (a+·)).sum = (xs.length : Int)*a + xs.sum := by
  induction xs with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

theorem total_prevalence (xs : List Int) :
    pairMass xs = ((xs.length : Int)-1)*xs.sum := by
  induction xs with
  | nil => simp [pairMass]
  | cons a t ih =>
    simp only [pairMass, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [shifted_sum, ih]
    ring

#print axioms total_prevalence
