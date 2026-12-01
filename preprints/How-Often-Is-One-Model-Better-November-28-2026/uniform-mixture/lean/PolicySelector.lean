import PolicyJumps

noncomputable section
open scoped BigOperators
namespace UniformPolicy

def signAvg {X : Type*} (flip : X → X) (xs : List X) (f : List X → ℝ) : ℝ :=
  match xs with
  | [] => f []
  | x::xt => (signAvg flip xt (fun ys => f (x::ys)) +
      signAvg flip xt (fun ys => f (flip x::ys)))/2

theorem signAvg_le {X : Type*} (flip : X → X) (xs : List X) (f g : List X → ℝ)
    (h : ∀ ys, f ys ≤ g ys) : signAvg flip xs f ≤ signAvg flip xs g := by
  induction xs generalizing f g with
  | nil => exact h []
  | cons x xs ih =>
      simp only [signAvg]
      linarith only [ih _ _ (fun ys => h (x::ys)), ih _ _ (fun ys => h (flip x::ys))]

theorem signAvg_sum {X Ω : Type*} [Fintype Ω] (flip : X → X) (xs : List X)
    (p : Ω → ℝ) (f : Ω → List X → ℝ) :
    signAvg flip xs (fun ys => ∑ a,p a*f a ys) =
      ∑ a,p a*signAvg flip xs (f a) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
      simp only [signAvg, ih]
      rw [← Finset.sum_add_distrib]
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring

def flipJump (j : Jump) : Jump := (j.1,-j.2)

theorem signAvg_jump (xs : List Jump) (f : List Jump → ℝ) :
    signAvg flipJump xs f = signed xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [signAvg,signed,flipJump,ih]

theorem signAvg_map {X : Type*} (flip : X → X) (xs : List X) (select : X → Jump)
    (h : ∀ x, select (flip x) = flipJump (select x)) (f : List Jump → ℝ) :
    signAvg flip xs (fun ys => f (ys.map select)) =
      signed (xs.map select) f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
      simp only [signAvg,List.map_cons,signed,h,flipJump]
      rw [ih (fun ys => f (select x::ys)), ih (fun ys => f (((select x).1, -(select x).2)::ys))]

theorem jensen_sq {Ω : Type*} [Fintype Ω] (p x : Ω → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hn : (∑ a,p a)=1) :
    (∑ a,p a*x a)^2 ≤ ∑ a,p a*(x a)^2 := by
  let u := ∑ a,p a*x a
  have h : (0:ℝ) ≤ ∑ a,p a*(x a-u)^2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hp a) (sq_nonneg _))
  have e (a : Ω) : p a*(x a-u)^2 = p a*(x a)^2+(-2*u)*(p a*x a)+u^2*p a := by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, hn] at h
  change 0 ≤ _ + (-2*u)*u + u^2*1 at h
  nlinarith only [h]

def curvePeak {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (fs : List (Ω → Jump)) (L : ℕ) : ℝ :=
  (Finset.range (L+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun t => (∑ a,p a*massAt (fs.map fun g => g a) t)^2)

theorem selector_jensen {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hn : (∑ a,p a)=1) (fs : List (Ω → Jump)) (L : ℕ) :
    curvePeak p fs L ≤ ∑ a,p a*peakSq (fs.map fun g => g a) L := by
  apply Finset.sup'_le
  intro t ht
  apply (jensen_sq p (fun a => massAt (fs.map fun g => g a) t) hp hn).trans
  apply Finset.sum_le_sum
  intro a _
  unfold peakSq
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun t => massAt (fs.map fun g => g a) t ^ 2) ht) (hp a)

def flipProfile {Ω : Type*} (g : Ω → Jump) (a : Ω) : Jump := flipJump (g a)

/-- A coupled selector is allowed to pick the jumps for all observations together.
The parameter grid can be arbitrarily large without increasing the right hand side. -/
theorem grid_free_selector {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hn : (∑ a,p a)=1) (fs : List (Ω → Jump)) (L : ℕ) :
    signAvg flipProfile fs (fun g => curvePeak p g L) ≤
      ∑ a,p a*(4 * (fs.map fun g => (g a).2^2).sum) := by
  apply (signAvg_le _ _ _ _ (fun g => selector_jensen p hp hn g L)).trans
  rw [signAvg_sum]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hp a)
  have he := signAvg_map (flipProfile (Ω:=Ω)) fs (fun g => g a) (fun _ => rfl)
    (fun g => peakSq g L)
  rw [he]
  simpa [List.map_map] using grid_free_jump_maximal (fs.map fun g => g a) L

end UniformPolicy
#print axioms UniformPolicy.grid_free_selector

