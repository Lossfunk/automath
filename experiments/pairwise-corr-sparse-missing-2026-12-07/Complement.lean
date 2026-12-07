import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

def moments (f : ℝ → ℝ) (xs : List (Bool × ℝ)) : ℝ :=
  (xs.map (fun p => f p.2)).sum

def keep (f : ℝ → ℝ) (xs : List (Bool × ℝ)) : ℝ :=
  (xs.map (fun p => if p.1 then f p.2 else 0)).sum

def dropped (f : ℝ → ℝ) (xs : List (Bool × ℝ)) : ℝ :=
  (xs.map (fun p => if p.1 then 0 else f p.2)).sum

-- Marginal totals minus partner omissions equal joint totals. Feed it
-- zero-padded x for sums and squares, and an observed indicator for counts.
theorem complement_moments (f : ℝ → ℝ) (xs : List (Bool × ℝ)) :
    moments f xs - dropped f xs = keep f xs := by
  induction xs with
  | nil => simp [moments, dropped, keep]
  | cons p ps ih =>
    rcases p with ⟨p, v⟩
    cases p <;> simp [moments, dropped, keep] at ih ⊢ <;> linarith

theorem joint_mask_count (a b : Bool) :
    (if a && b then (1 : ℤ) else 0) =
    1 - (if a then 0 else 1) - (if b then 0 else 1) +
        (if !a && !b then 1 else 0) := by
  cases a <;> cases b <;> decide

def rawX (rows : List (ℝ × ℝ)) : ℝ := (rows.map Prod.fst).sum
def rawY (rows : List (ℝ × ℝ)) : ℝ := (rows.map Prod.snd).sum
def rawXY (rows : List (ℝ × ℝ)) : ℝ :=
  (rows.map (fun p => p.1 * p.2)).sum

theorem two_pass_gram (rows : List (ℝ × ℝ)) (a b : ℝ) :
  (rows.map (fun p => (p.1 - a) * (p.2 - b))).sum =
    rawXY rows - b * rawX rows - a * rawY rows + (rows.length : ℝ) * a * b := by
  induction rows with
  | nil => simp [rawXY,rawX,rawY]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih, rawXY, rawX, rawY,
               List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

#print axioms complement_moments
#print axioms joint_mask_count
#print axioms two_pass_gram

theorem affine_residual (x mean origin scale : ℝ) :
    (x - origin) / scale - (mean - origin) / scale =
      (x - mean) / scale := by
  rw [← sub_div]
  ring

#print axioms affine_residual

-- With exactly two joint observations, covariance has the sign of
-- the product of the two ordered differences, with no floating subtraction needed.
theorem pair_gram (a b c d : ℝ) :
    (a - (a+b)/2) * (c - (c+d)/2) + (b - (a+b)/2) * (d - (c+d)/2)
      = (a-b)*(c-d)/2 := by ring

#print axioms pair_gram

-- All rows of a run have the same partner-availability bit. Their
-- sufficient statistics can be pooled first and then used or dropped at once.
theorem run_pooling (f : ℝ → ℝ) (b : Bool) (xs : List ℝ) :
    dropped f (xs.map (fun x => (b,x))) =
      (if b then 0 else (xs.map f).sum) := by
  cases b <;> induction xs <;> simp_all [dropped, List.map_map, Function.comp_def]

#print axioms run_pooling
