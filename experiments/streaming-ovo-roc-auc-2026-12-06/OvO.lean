import Lean

/-- Doubled pair score: strict win is 2, tie is 1. -/
def pairScore (pos neg : Int) : Nat :=
  if pos < neg then 0 else if pos = neg then 1 else 2

def ltCount (xs : List Int) (x : Int) : Nat :=
  (xs.filter (· < x)).length

def leCount (xs : List Int) (x : Int) : Nat :=
  (xs.filter (· ≤ x)).length

/-- Both insertion boundaries suffice, regardless of the internal order of ties. -/
theorem boundaries_count (ps : List Int) (s : Int) :
    (ps.map (fun p => pairScore p s)).sum + ltCount ps s + leCount ps s =
    2 * ps.length := by
  induction ps with
  | nil => simp [ltCount, leCount]
  | cons p ps ih =>
    rcases Int.lt_trichotomy p s with h | h | h
    · have hle : p ≤ s := by omega
      simp [ltCount, leCount, pairScore, h, hle] at *
      omega
    · subst p
      simp [ltCount, leCount, pairScore] at *
      omega
    · have hn : ¬ p < s := by omega
      have hne : p ≠ s := by omega
      have hle : ¬ p ≤ s := by omega
      simp [ltCount, leCount, pairScore, hn, hne, hle] at *
      omega

/-- For a competing label, grouping the rows is just adding their integer counts. -/
theorem grouped_negatives (ns ms : List Int) (ps : List Int) :
    ((ns ++ ms).map (fun x => (ps.map (fun p => pairScore p x)).sum)).sum =
      (ns.map (fun x => (ps.map (fun p => pairScore p x)).sum)).sum +
      (ms.map (fun x => (ps.map (fun p => pairScore p x)).sum)).sum := by
  induction ns with
  | nil => simp
  | cons a t ih =>
    rw [List.cons_append, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

#print axioms boundaries_count
#print axioms grouped_negatives
