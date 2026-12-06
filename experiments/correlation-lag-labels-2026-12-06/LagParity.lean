import Lean.Elab.Tactic.Omega

def scoreIndex (m : Nat) := (m - 1) / 2
def helperIndex (n m : Nat) := (n + m - 1) / 2 - n / 2
def mismatch (n m : Nat) := if n % 2 = 1 ∧ m % 2 = 0 then 1 else 0

theorem helper_index_error (n m : Nat) (hn : n > 0) (hm : m > 0) :
    helperIndex n m = scoreIndex m + mismatch n m := by
  unfold helperIndex scoreIndex mismatch
  by_cases h : n % 2 = 1 ∧ m % 2 = 0
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

theorem lag_at_index (m k : Nat) (hm : m > 0) :
    (1 : Int) - (m : Int) + (scoreIndex m : Int) + (k : Int)
      = (k : Int) - ((m / 2 : Nat) : Int) := by
  unfold scoreIndex
  omega

theorem offset_is_exact (n m k : Nat) (hn : n > 0) (hm : m > 0) :
    (1 : Int) - (m : Int) + (helperIndex n m : Int) + (k : Int) =
      (k : Int) - ((m / 2 : Nat) : Int) + ((mismatch n m : Nat) : Int) := by
  rw [helper_index_error n m hn hm]
  have h := lag_at_index m k hm
  omega

#print axioms helper_index_error
#print axioms lag_at_index
#print axioms offset_is_exact
