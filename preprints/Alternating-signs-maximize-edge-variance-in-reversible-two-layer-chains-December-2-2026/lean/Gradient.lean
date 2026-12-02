import PathExpectation

open scoped BigOperators
namespace EdgeVariance
variable {V : Type*} [Fintype V]

def gradient (H : V → ℝ) (x y : V) : ℝ := H y-H x

theorem gradient_anti (H : V → ℝ) (x y : V) : gradient H x y = -gradient H y x := by
  unfold gradient; ring

theorem drift_gradient (P : V → V → ℝ) (hK : isKernel P) (H : V → ℝ) (x : V) :
    drift P (gradient H) x = act P H x-H x := by
  unfold drift gradient act
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hK.2,one_mul]

theorem path_gradient (P : V → V → ℝ) (H : V → ℝ) (F : ℝ → ℝ)
    (n : ℕ) (x : V) (t : ℝ) :
    pathEval P (gradient H) F n (fun _ => 1) x t =
      iter P (fun y => F (t+H y-H x)) n x := by
  induction n generalizing x t with
  | zero => simp [pathEval,iter,add_sub_cancel_right]
  | succ n ih =>
    rw [pathEval,iter]
    unfold act
    apply Finset.sum_congr rfl
    intro y _
    rw [show shift (fun _ : ℕ => (1:ℝ)) = (fun _ => 1) from rfl,ih]
    congr 1
    congr 1
    funext z
    congr 1
    unfold gradient
    ring

theorem iter_normalized_bound (P : V → V → ℝ) (hK : isKernel P)
    (g : V → ℝ) (c : ℝ) (hg : ∀ x, g x ≤ c) (n : ℕ) (x : V) :
    iter P g n x ≤ c := by
  induction n generalizing x with
  | zero => exact hg x
  | succ n ih =>
    rw [iter,act]
    calc
      _ ≤ ∑ y, P x y*c := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ih y) (hK.1 x y))
      _ = c := by rw [← Finset.sum_mul,hK.2,one_mul]

theorem flat_variance_of_gradient (π : V → ℝ) (P : V → V → ℝ)
    (hK : isKernel P) (hB : balance π P) (H : V → ℝ) (n : ℕ) :
    actualVariance π P (gradient H) n (fun _ => 1) =
      ∑ x, π x * iter P (fun y => (H y-H x)^2) n x := by
  rw [variance_eq_moment π P _ hB (gradient_anti H) hK]
  unfold moment
  apply Finset.sum_congr rfl
  intro x _
  have h := pathEval_square P (gradient H) hK n (fun _ => 1) x 0
  rw [path_gradient] at h
  simpa using congrArg (fun z => π x*z) h.symm

theorem exact_harmonic_gradient (π : V → ℝ) (P : V → V → ℝ)
    (hb : balance π P) (hπ : ∀ x, 0 ≤ π x) (hK : isKernel P) (H : V → ℝ)
    (side : V → Bool) (hP : switches P side)
    (s : Bool) (harm : ∀ x, side x=s → act P H x=H x)
    (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i, |w i|≤1) :
    actualVariance π P (gradient H) n w ≤ actualVariance π P (gradient H) n (alternating 1) ∧
    actualVariance π P (gradient H) n (alternating 1) =
      2*(n:ℝ)*oneStepSecond π P (gradient H) -
        ∑ x, π x * iter P (fun y => (H y-H x)^2) n x := by
  have hh (x : V) (he : side x=s) : drift P (gradient H) x=0 := by
    rw [drift_gradient P hK H x,harm x he,sub_self]
  have ht := exact_worst_variance π P (gradient H) hb (gradient_anti H)
    hπ hK side hP s hh n w hw
  rwa [flat_variance_of_gradient π P hK hb H n] at ht

theorem endpoint_bounded (π : V → ℝ) (P : V → V → ℝ) (hK : isKernel P)
    (hπ : ∀ x, 0 ≤ π x) (ht : ∑ x, π x=1) (H : V → ℝ) (L : ℝ)
    (hL : ∀ x y, (H y-H x)^2 ≤ L) (n : ℕ) :
    (∑ x, π x * iter P (fun y => (H y-H x)^2) n x) ≤ L := by
  calc
    _ ≤ ∑ x, π x * L := Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left (iter_normalized_bound P hK _ L (hL x) n x) (hπ x))
    _ = L := by rw [← Finset.sum_mul,ht,one_mul]

end EdgeVariance
#print axioms EdgeVariance.exact_harmonic_gradient
#print axioms EdgeVariance.endpoint_bounded
