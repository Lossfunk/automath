import Lean.Elab.Tactic.Omega
def FreeRun (isFree : Nat → Prop) (start size : Nat) : Prop :=
  ∀ offset < size, isFree (start + offset)

theorem freeRun_split (p : Nat → Prop) (start a b : Nat) :
    FreeRun p start (a+b) ↔ FreeRun p start a ∧ FreeRun p (start+a) b := by
  constructor
  · intro h
    constructor
    · intro j hj
      exact h j (by omega)
    · intro j hj
      have hj' := h (a+j) (by omega)
      simpa only [Nat.add_assoc] using hj'
  · rintro ⟨ha,hb⟩ j hj
    by_cases h : j < a
    · exact ha j h
    · have hh := hb (j-a) (by omega)
      have eq : start+a+(j-a)=start+j := by omega
      rwa [eq] at hh
#print axioms freeRun_split

def shiftAnd (base suffix : Nat → Bool) (width : Nat) (i : Nat) : Bool :=
  base i && suffix (i + width)

theorem shiftAnd_spec (p : Nat → Prop) (base suffix : Nat → Bool) (a b : Nat)
    (hb : ∀ i, base i = true ↔ FreeRun p i a)
    (hs : ∀ i, suffix i = true ↔ FreeRun p i b) (i : Nat) :
    shiftAnd base suffix a i = true ↔ FreeRun p i (a+b) := by
  unfold shiftAnd
  rw [Bool.and_eq_true, hb, hs, freeRun_split]

theorem reject_through_occupied (p : Nat → Prop) (start k occupied : Nat)
    (h1 : occupied < start+k) (hbad : ¬ p occupied) :
    ∀ cand, start ≤ cand → cand ≤ occupied → ¬ FreeRun p cand k := by
  intro cand hh hi hf
  have ht := hf (occupied-cand) (by omega)
  apply hbad
  have heq : cand + (occupied-cand) = occupied := by omega
  rwa [heq] at ht

#print axioms shiftAnd_spec
#print axioms reject_through_occupied
