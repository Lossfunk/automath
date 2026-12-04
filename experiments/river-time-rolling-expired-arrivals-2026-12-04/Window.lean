import Mathlib.Data.Int.Basic

namespace LateWindow

variable {α : Type}

def live (stamp : α → ℤ) (w width : ℤ) (history : List α) : List α :=
  history.filter (fun x => decide (w-width < stamp x))

theorem cutoff_compose (stamp : α → ℤ) (w q width : ℤ) (h : w ≤ q)
    (history : List α) :
    live stamp q width (live stamp w width history) = live stamp q width history := by
  induction history with
  | nil => rfl
  | cons x xs ih =>
    by_cases h1 : w-width < stamp x
    · by_cases h2 : q-width < stamp x
      · simp only [live, List.filter_cons, h1, h2, decide_true, if_true] at *
        simp [ih]
      · simp only [live, List.filter_cons, h1, h2, decide_true, decide_false, if_true, if_false] at *
        exact ih
    · have h2 : ¬ q-width < stamp x := by omega
      simp only [live, List.filter_cons, h1, h2, decide_false, if_false] at *
      exact ih

theorem permanently_expired (stamp w q width : ℤ)
    (hw : w ≤ q) (hx : stamp ≤ w-width) : stamp ≤ q-width := by omega

/-- The list models membership with multiplicity, in arrival order. -/
def step (stamp : α → ℤ) (width : ℤ) (s : ℤ × List α) (x : α) : ℤ × List α :=
  if s.1-width < stamp x then
    let q := max s.1 (stamp x)
    (q, live stamp q width s.2 ++ [x])
  else s

theorem step_exact (stamp : α → ℤ) (w width : ℤ) (hwidth : 0 < width)
    (history : List α) (x : α) :
    step stamp width (w,live stamp w width history) x =
      (max w (stamp x), live stamp (max w (stamp x)) width (history ++ [x])) := by
  have hw : w ≤ max w (stamp x) := by omega
  by_cases hx : w-width < stamp x
  · have hnew : max w (stamp x)-width < stamp x := by
      simp only [Int.max_def]; split_ifs <;> omega
    simp only [step, hx, if_true]
    rw [cutoff_compose _ _ _ _ hw]
    unfold live
    simp [List.filter_append, hnew]
  · have hle : stamp x ≤ w := by omega
    simp only [step, hx, if_false, Int.max_eq_left hle]
    unfold live
    simp [List.filter_append, hx]

def high (stamp : α → ℤ) (w : ℤ) (xs : List α) : ℤ :=
  xs.foldl (fun z x => max z (stamp x)) w

theorem whole_trace (stamp : α → ℤ) (initial width : ℤ) (hwidth : 0 < width)
    (history new : List α) :
    new.foldl (step stamp width) (high stamp initial history,
        live stamp (high stamp initial history) width history) =
      (high stamp initial (history++new),
        live stamp (high stamp initial (history++new)) width (history++new)) := by
  induction new generalizing history with
  | nil => simp
  | cons x xs ih =>
    have ha : high stamp initial (history ++ [x]) =
        max (high stamp initial history) (stamp x) := by
      simp [high, List.foldl_append]
    change xs.foldl (step stamp width)
      (step stamp width (high stamp initial history,
        live stamp (high stamp initial history) width history) x) = _
    rw [step_exact _ _ _ hwidth, ← ha]
    simpa [List.append_assoc] using ih (history ++ [x])

theorem high_ge_seed (stamp : α → ℤ) (w : ℤ) (xs : List α) :
    w ≤ high stamp w xs := by
  induction xs generalizing w with
  | nil => change w ≤ w; omega
  | cons x xs ih =>
    change w ≤ high stamp (max w (stamp x)) xs
    exact Int.le_trans (show w ≤ max w (stamp x) from by omega) (ih _)

theorem stamp_le_high (stamp : α → ℤ) (w : ℤ) (xs : List α) {x : α}
    (hm : x ∈ xs) : stamp x ≤ high stamp w xs := by
  induction xs generalizing w with
  | nil => cases hm
  | cons y ys ih =>
    change stamp x ≤ high stamp (max w (stamp y)) ys
    simp only [List.mem_cons] at hm
    rcases hm with h | h
    · subst y
      exact Int.le_trans (show stamp x ≤ max w (stamp x) from by omega) (high_ge_seed stamp _ ys)
    · exact ih _ h

end LateWindow
#print axioms LateWindow.cutoff_compose
#print axioms LateWindow.permanently_expired
#print axioms LateWindow.step_exact
#print axioms LateWindow.whole_trace
#print axioms LateWindow.stamp_le_high
