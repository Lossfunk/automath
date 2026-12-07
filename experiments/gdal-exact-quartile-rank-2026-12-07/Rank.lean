import Lean

def q1 (n : Nat) : Nat := (n - 1) / 4
def medianRank (n : Nat) : Nat := (n - 1) / 2
def q3 (n : Nat) : Nat := n - n / 4 - 1
def p95 (n : Nat) : Nat := n - n / 20 - 1

-- Each (zero-based) rank k is the first whose cumulative count k+1
-- reaches its exact fraction, and it never leaves an n-element window.
theorem q1_nearest (n : Nat) (hn : 0 < n) :
    q1 n < n ∧ 4 * q1 n < n ∧ n ≤ 4 * (q1 n + 1) := by
  unfold q1; omega

theorem median_nearest (n : Nat) (hn : 0 < n) :
    medianRank n < n ∧ 2 * medianRank n < n ∧ n ≤ 2 * (medianRank n + 1) := by
  unfold medianRank; omega

theorem q3_nearest (n : Nat) (hn : 0 < n) :
    q3 n < n ∧ 4 * q3 n < 3 * n ∧ 3 * n ≤ 4 * (q3 n + 1) := by
  unfold q3; omega

theorem p95_nearest (n : Nat) (hn : 0 < n) :
    p95 n < n ∧ 20 * p95 n < 19 * n ∧ 19 * n ≤ 20 * (p95 n + 1) := by
  unfold p95; omega

theorem q3_identity (n : Nat) : q3 n = (3 * n - 1) / 4 := by
  unfold q3; omega

theorem p95_identity (n : Nat) : p95 n = (19 * n - 1) / 20 := by
  unfold p95; omega

theorem q3_witness : q3 6249999 = 4687499 := by decide

#print axioms q1_nearest
#print axioms median_nearest
#print axioms q3_nearest
#print axioms p95_nearest
#print axioms q3_identity
#print axioms p95_identity
#print axioms q3_witness

def findBin : List Nat → Nat → Option Nat
  | [], _ => none
  | b :: tail, r =>
      if r < b then some 0 else (findBin tail (r - b)).map Nat.succ

theorem histogram_rank (counts : List Nat) (r : Nat) (hr : r < counts.sum) :
    ∃ i, findBin counts r = some i ∧
      (counts.take i).sum ≤ r ∧ r < (counts.take (i + 1)).sum := by
  induction counts generalizing r with
  | nil => simp at hr
  | cons b tail ih =>
    by_cases hb : r < b
    · exact ⟨0, by simp [findBin, hb], by simp, by simpa using hb⟩
    · have htail : r - b < tail.sum := by
        simp only [List.sum_cons] at hr
        omega
      obtain ⟨i, hi, hlow, hhigh⟩ := ih (r - b) htail
      refine ⟨i + 1, ?_, ?_, ?_⟩
      · simp [findBin, hb, hi]
      · simp only [List.take_succ_cons, List.sum_cons]
        omega
      · simp only [List.take_succ_cons, List.sum_cons]
        omega

#print axioms histogram_rank
