import Lean

/-- Counts are obtained by taking f to be an indicator of a value or threshold. -/
def walk (f : Int → Int) (l : Int) : Nat → Int
  | 0 => 0
  | n + 1 => f l + walk f (l+1) n

theorem walk_append (f : Int → Int) (l : Int) (n : Nat) :
    walk f l (n+1) = walk f l n + f (l + n) := by
  induction n generalizing l with
  | zero => simp [walk]
  | succ n ih =>
    have aux : l + 1 + (n : Int) = l + (↑(n+1) : Int) := by omega
    change f l + walk f (l+1) (n+1) =
      (f l + walk f (l+1) n) + f (l + (↑(n+1) : Int))
    rw [ih, aux]
    omega

theorem roll (f : Int → Int) (l : Int) (n : Nat) (h : 0 < n) :
    walk f (l+1) n = walk f l n - f l + f (l+n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [walk_append f (l+1) n]
    have aux : l + 1 + (n : Int) = l + (↑(n+1) : Int) := by omega
    rw [aux]
    change walk f (l+1) n + f (l + (↑(n+1) : Int)) =
      (f l + walk f (l+1) n) - f l + f (l + (↑(n+1) : Int))
    omega

theorem two_runs (f : Int → Int) (a b : Int) (m n : Nat)
    (hm : 0 < m) (hn : 0 < n) :
    walk f (a+1) m + walk f (b+1) n =
      walk f a m + walk f b n - f a - f b + f (a+m) + f (b+n) := by
  rw [roll f a m hm, roll f b n hn]
  omega

theorem lane_address (r a s q j : Int) :
    (r + s*q) + (a + s*j) = r+a+s*(q+j) := by
  rw [Int.mul_add]
  omega

theorem rank_unique (below atMost : Int → Int) (k u v : Int)
    (sep : ∀ a b, a < b → atMost a ≤ below b)
    (hu : below u ≤ k ∧ k < atMost u)
    (hv : below v ≤ k ∧ k < atMost v) : u = v := by
  by_cases h : u < v
  · have hh := sep u v h
    omega
  · by_cases h' : v < u
    · have hh := sep v u h'
      omega
    · omega

#print axioms walk_append
#print axioms roll
#print axioms two_runs
#print axioms lane_address
#print axioms rank_unique

def masked (f : Int → Int) (mask : Int → Bool) (i : Int) : Int :=
  if mask i then f i else 0

theorem membership_delta (f : Int → Int) (old new : Int → Bool) (i : Int) :
    masked f new i = masked f old i -
      masked f (fun j => old j && !new j) i +
      masked f (fun j => new j && !old j) i := by
  cases ho : old i <;> cases hn : new i <;> simp [masked, ho, hn]

theorem count_delta (f : Int → Int) (old new : Int → Bool) (l : Int) (n : Nat) :
    walk (masked f new) l n = walk (masked f old) l n -
      walk (masked f (fun j => old j && !new j)) l n +
      walk (masked f (fun j => new j && !old j)) l n := by
  induction n generalizing l with
  | zero => simp [walk]
  | succ n ih =>
    simp only [walk]
    have h := ih (l+1)
    have h' := membership_delta f old new l
    omega

#print axioms membership_delta
#print axioms count_delta
