import Lean

-- On a finite ordered alphabet (e.g. ordered binary64 values), the first
-- representable value after a breakpoint turns > into a searchable ≥.
theorem strict_as_event (x b next : Nat)
    (higher : b < next)
    (least : ∀ y : Nat, b < y → next ≤ y) :
    b < x ↔ next ≤ x :=
  ⟨fun h => least x h, fun h => Nat.lt_of_lt_of_le higher h⟩

-- An upper cut closes at its equality atom. A lower cut opens after it.
theorem rectangular_atom (a d lo hi bottom : Nat) :
    (2 * lo + 1 < a ∧ a < 2 * hi + 1 ∧ bottom < d) ↔
    (2 * lo + 2 ≤ a ∧ a < 2 * hi + 1 ∧ bottom + 1 ≤ d) := by
  omega

def first : List (Bool × Nat) → Option Nat
  | [] => none
  | (yes, value) :: tail => if yes then some value else first tail

def put (old : Option Nat) (row : Bool × Nat) : Option Nat :=
  if row.1 then some row.2 else old

theorem reverse_paint (rows : List (Bool × Nat)) :
    rows.reverse.foldl put none = first rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    cases row
    rfl

theorem same_predicates (labels : List Nat) (p q : Nat → Bool)
    (same : ∀ x ∈ labels, p x = q x) :
    first (labels.map (fun i => (p i, i))) =
       first (labels.map (fun i => (q i, i))) := by
  induction labels with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, first]
    rw [same i (by simp)]
    rw [ih (fun x hx => same x (by simp [hx]))]

#print axioms strict_as_event
#print axioms rectangular_atom
#print axioms reverse_paint
#print axioms same_predicates

-- A coarse bucket is safe only when its rank agrees at both extrema.
theorem bucket_rank_constant (rank : Nat → Nat)
    (mono : ∀ a b, a ≤ b → rank a ≤ rank b)
    (a x b : Nat) (lower : a ≤ x) (upper : x ≤ b)
    (flat : rank a = rank b) : rank x = rank a := by
  apply Nat.le_antisymm
  · rw [flat]
    exact mono x b upper
  · exact mono a x lower

#print axioms bucket_rank_constant
