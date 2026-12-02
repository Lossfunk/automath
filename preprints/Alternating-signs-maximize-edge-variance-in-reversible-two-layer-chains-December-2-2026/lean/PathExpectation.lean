import Alternating

open scoped BigOperators
namespace EdgeVariance
variable {V : Type*} [Fintype V]

/-- Enumerate finite paths by their step probabilities, accumulating their
weighted edge score, then apply the chosen test function. -/
def pathEval (P A : V → V → ℝ) (F : ℝ → ℝ) : ℕ → (ℕ → ℝ) → V → ℝ → ℝ
  | 0, _, _, acc => F acc
  | n+1, w, x, acc => ∑ y, P x y *
      pathEval P A F n (shift w) y (acc+w 0*A x y)

theorem pathEval_one (P A : V → V → ℝ) (hP : isKernel P)
    (n : ℕ) (w : ℕ → ℝ) (x : V) (t : ℝ) :
    pathEval P A (fun _ => 1) n w x t = 1 := by
  induction n generalizing w x t with
  | zero => rfl
  | succ n ih => simp [pathEval,ih,hP.2]

theorem pathEval_linear (P A : V → V → ℝ) (hP : isKernel P)
    (n : ℕ) (w : ℕ → ℝ) (x : V) (t : ℝ) :
    pathEval P A id n w x t = t+conditionalMean P A n w x := by
  induction n generalizing w x t with
  | zero => simp [pathEval,conditionalMean]
  | succ n ih =>
    simp only [pathEval,ih,conditionalMean]
    simp only [add_assoc,mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,hP.2,one_mul]

theorem pathEval_square (P A : V → V → ℝ) (hP : isKernel P)
    (n : ℕ) (w : ℕ → ℝ) (x : V) (t : ℝ) :
    pathEval P A (fun z => z^2) n w x t =
      t^2 + 2*t*conditionalMean P A n w x + conditionalSecond P A n w x := by
  induction n generalizing w x t with
  | zero => simp [pathEval,conditionalMean,conditionalSecond]
  | succ n ih =>
    rw [pathEval,conditionalMean,conditionalSecond]
    simp only [ih,Finset.mul_sum]
    calc
      _ = ∑ y, (P x y*t^2 + 2*t*(P x y*(w 0*A x y + conditionalMean P A n (shift w) y)) +
          P x y*((w 0*A x y)^2 + 2*(w 0*A x y)*conditionalMean P A n (shift w) y +
            conditionalSecond P A n (shift w) y)) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,← Finset.sum_mul,hP.2 x,one_mul]

def actualVariance (π : V → ℝ) (P A : V → V → ℝ) (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ x, π x * pathEval P A (fun z => z^2) n w x 0) -
  (∑ x, π x * pathEval P A id n w x 0)^2

theorem variance_eq_moment (π : V → ℝ) (P A : V → V → ℝ)
    (hb : balance π P) (ha : ∀ x y, A x y = -(A y x)) (hK : isKernel P)
    (n : ℕ) (w : ℕ → ℝ) : actualVariance π P A n w = moment π P A n w := by
  simp [actualVariance,pathEval_square P A hK,pathEval_linear P A hK,
    weighted_mean_zero π P A hb ha (stationary_of_balance π P hb hK),moment]

theorem exact_worst_variance (π : V → ℝ) (P A : V → V → ℝ)
    (hb : balance π P) (ha : ∀ x y, A x y = -(A y x))
    (hπ : ∀ x, 0 ≤ π x) (hK : isKernel P)
    (side : V → Bool) (hP : switches P side)
    (s : Bool) (hg : ∀ x, side x = s → drift P A x = 0)
    (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    actualVariance π P A n w ≤ actualVariance π P A n (alternating 1) ∧
    actualVariance π P A n (alternating 1) =
      2*(n : ℝ)*oneStepSecond π P A - actualVariance π P A n (fun _ => 1) := by
  simp only [variance_eq_moment π P A hb ha hK]
  constructor
  · exact max_alternating π P A hb ha hπ hK side hP s hg n w hw 1 (by norm_num)
  · exact eq_sub_of_add_eq (alternating_identity π P A hb ha hπ hK side hP s hg n 1 (by norm_num))

end EdgeVariance
#print axioms EdgeVariance.exact_worst_variance
