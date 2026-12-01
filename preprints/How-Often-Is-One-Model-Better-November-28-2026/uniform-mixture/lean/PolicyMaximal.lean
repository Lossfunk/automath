import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace UniformPolicy

/-- Average over independent signs of a walk with fixed successive step sizes.
The state keeps both the signed endpoint and the running absolute maximum. -/
def walk (steps : List ℝ) (s m : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  match steps with
  | [] => f s m
  | a :: as =>
      (walk as (s+a) (max m |s+a|) f + walk as (s-a) (max m |s-a|) f)/2

theorem walk_const (steps : List ℝ) (s m c : ℝ) :
    walk steps s m (fun _ _ => c) = c := by
  induction steps generalizing s m with
  | nil => rfl
  | cons a as ih => simp only [walk, ih]; ring

theorem walk_add (steps : List ℝ) (s m : ℝ) (f g : ℝ → ℝ → ℝ) :
    walk steps s m (fun a b => f a b + g a b) =
      walk steps s m f + walk steps s m g := by
  induction steps generalizing s m with
  | nil => rfl
  | cons a as ih => simp only [walk, ih]; ring

theorem walk_smul (steps : List ℝ) (s m c : ℝ) (f : ℝ → ℝ → ℝ) :
    walk steps s m (fun a b => c * f a b) = c * walk steps s m f := by
  induction steps generalizing s m with
  | nil => rfl
  | cons a as ih => simp only [walk, ih]; ring

theorem walk_le (steps : List ℝ) (s m : ℝ) (f g : ℝ → ℝ → ℝ)
    (h : ∀ a b, f a b ≤ g a b) : walk steps s m f ≤ walk steps s m g := by
  induction steps generalizing s m with
  | nil => exact h _ _
  | cons a as ih =>
    simp only [walk]
    linarith only [ih (s+a) (max m |s+a|), ih (s-a) (max m |s-a|)]

theorem endpoint_mean (steps : List ℝ) (s m : ℝ) :
    walk steps s m (fun a _ => a) = s := by
  induction steps generalizing s m with
  | nil => rfl
  | cons a as ih => simp only [walk, ih]; ring

theorem endpoint_second (steps : List ℝ) (s m : ℝ) :
    walk steps s m (fun a _ => a^2) = s^2 + (steps.map fun a => a^2).sum := by
  induction steps generalizing s m with
  | nil => simp [walk]
  | cons a as ih => simp only [walk, ih, List.map_cons, List.sum_cons]; ring

theorem abs_endpoint_ge (steps : List ℝ) (s m : ℝ) :
    |s| ≤ walk steps s m (fun a _ => |a|) := by
  rw [abs_le]
  constructor
  · have h := walk_le steps s m (fun a _ => -|a|) (fun a _ => a) (fun a _ => neg_abs_le a)
    have he : (fun (a : ℝ) (_ : ℝ) => -|a|) = fun a _ => (-1:ℝ)*|a| := by
      funext a b; ring
    rw [he, walk_smul, endpoint_mean, neg_one_mul] at h
    exact h
  · simpa only [endpoint_mean] using
      walk_le steps s m (fun a _ => a) (fun a _ => |a|) (fun a _ => le_abs_self a)

theorem raise_record (s m : ℝ) :
    (max m |s|)^2 - m^2 ≤ 2 * (max m |s| - m) * |s| := by
  rcases le_total |s| m with h | h
  · simp [max_eq_left h]
  · rw [max_eq_right h]
    nlinarith only [sq_nonneg (|s|-m)]

theorem growth (steps : List ℝ) (s m : ℝ) :
    walk steps s m (fun _ b => b^2) - m^2 ≤
      2 * walk steps s m (fun a b => (b-m)*|a|) := by
  induction steps generalizing s m with
  | nil => simp [walk]
  | cons a as ih =>
    have hstep (u : ℝ) :
        walk as u (max m |u|) (fun _ b => b^2) - m^2 ≤
          2 * walk as u (max m |u|) (fun e b => (b-m)*|e|) := by
      let v := max m |u|
      have h₀ := ih u v
      have h₁ := raise_record u m
      have h₂ : 2*(v-m)*|u| ≤ 2*(v-m)*walk as u v (fun e _ => |e|) :=
        mul_le_mul_of_nonneg_left (abs_endpoint_ge as u v)
          (mul_nonneg (by norm_num) (sub_nonneg.mpr (le_max_left ..)))
      have h₃ :
          walk as u v (fun e b => (b-m)*|e|) =
            walk as u v (fun e b => (b-v)*|e|) +
              (v-m)*walk as u v (fun e _ => |e|) := by
        rw [show (fun (e b : ℝ) => (b-m)*|e|) =
          (fun e b => (b-v)*|e| + (v-m)*|e|) by funext e b; ring, walk_add, walk_smul]
      change v^2-m^2 ≤ 2*(v-m)*|u| at h₁
      change walk as u v (fun _ b => b^2) - m^2 ≤
          2 * walk as u v (fun e b => (b-m)*|e|)
      rw [h₃]
      linarith only [h₀,h₁,h₂]
    simp only [walk]
    linarith only [hstep (s+a),hstep (s-a)]

theorem maximal_second (steps : List ℝ) :
    walk steps 0 0 (fun _ b => b^2) ≤ 4 * (steps.map fun a => a^2).sum := by
  have h := growth steps 0 0
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  have h' := walk_le steps 0 0 (fun a b => 2*(b*|a|))
    (fun a b => (1/2:ℝ)*b^2+2*a^2) (fun a b => by
      nlinarith only [sq_nonneg (b-2*|a|), sq_abs a])
  rw [walk_smul, walk_add, walk_smul, walk_smul, endpoint_second] at h'
  norm_num at h'
  linarith only [h,h']

end UniformPolicy
#print axioms UniformPolicy.maximal_second

