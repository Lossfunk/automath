import Lean

/-- Forward-edge walks in a component topological numbering. -/
inductive Walk : Nat → List Nat → Nat → Prop
  | nil (a : Nat) : Walk a [] a
  | step {a b c : Nat} {rest : List Nat} (ab : a ≤ b) (w : Walk b rest c) :
      Walk a (b :: rest) c

theorem walk_mono {a b : Nat} {l : List Nat} (w : Walk a l b) : a ≤ b := by
  induction w with
  | nil => omega
  | step ab _ ih => omega

theorem closed_walk_stays {a b : Nat} {l : List Nat} (w : Walk a l b)
    (ha : b ≤ a) : ∀ c ∈ l, c = a := by
  induction w with
  | nil => simp
  | @step a b c rest ab w ih =>
    have bc := walk_mono w
    have eq : b = a := by omega
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with h | h
    · omega
    · have hx' := ih (by omega) x h
      omega

def gain (base : Int) (chosen : Option Int) : Int :=
  match chosen with | none => 0 | some n => n-base

theorem restore_baseline (base : Int) (chosen : Option Int) :
    base + gain base chosen = chosen.getD base := by
  cases chosen <;> simp [gain] <;> omega

theorem external_dominated (w baseline : Int) (h : w ≤ baseline) :
    gain baseline (some w) ≤ gain baseline none := by
  simp [gain]
  omega

def addRestored (xs : List (Int × Option Int)) : Int :=
  (xs.map fun x => x.2.getD x.1).sum

theorem restoration_sum (xs : List (Int × Option Int)) :
    addRestored xs =
    (xs.map Prod.fst).sum + (xs.map fun x => gain x.1 x.2).sum := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [addRestored, List.map_cons, List.sum_cons] at *
    have tmp := restore_baseline h.1 h.2
    omega

/-- Taking a maximizer in every independent component maximizes their sum. -/
theorem sum_le_of_componentwise (xs : List (Int × Int))
    (h : ∀ x ∈ xs, x.1 ≤ x.2) :
    (xs.map Prod.fst).sum ≤ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hp := h p (by simp)
    have hs := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons]
    omega

#print axioms closed_walk_stays
#print axioms restore_baseline
#print axioms external_dominated
#print axioms restoration_sum
#print axioms sum_le_of_componentwise
