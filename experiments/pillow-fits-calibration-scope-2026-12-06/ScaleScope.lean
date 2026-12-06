import Lean

/-- Use an image HDU's calibration first. A primary-header fallback is opt-in. -/
def resolve (localCard primaryCard : Option Int) (inherit : Bool) (d : Int) : Int :=
  localCard.getD (if inherit then primaryCard.getD d else d)

theorem local_wins (x : Int) (p : Option Int) (i : Bool) (d : Int) :
    resolve (some x) p i d = x := rfl

theorem no_inherit (l p q : Option Int) (d : Int) :
    resolve l p false d = resolve l q false d := rfl

theorem inherit_missing (x d : Int) :
    resolve none (some x) true d = x := rfl

def physical (z s x : Int) := z + s*x

theorem additive_error (z s x delta : Int) :
    physical (z+delta) s x - physical z s x = delta := by
  unfold physical
  omega

theorem valid_word (u : Int) (lo : 0 ≤ u) (hi : u < 65536) :
    (if u < 32768 then u else u-65536) + 32768 = (u+32768) % 65536 := by
  split <;> omega

#print axioms local_wins
#print axioms no_inherit
#print axioms inherit_missing
#print axioms additive_error
#print axioms valid_word
