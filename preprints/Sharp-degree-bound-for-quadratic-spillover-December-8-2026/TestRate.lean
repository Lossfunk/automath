import Bicliques

open scoped BigOperators
open Finset
noncomputable section
namespace Spillover

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem avg_const (a : ℝ) : avg (fun _ : Cube V => a) = a := by
  have hp : (0:ℝ) < Fintype.card (Cube V) := by exact_mod_cast Fintype.card_pos
  unfold avg
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem avg_add (f g : Cube V → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [sum_add_distrib,add_div]

theorem centered_square (f : Cube V → ℝ) :
    avg (fun x => (f x - avg f)^2) = variance f := by
  have he : (fun x => (f x - avg f)^2) =
      fun x => (f x)^2 + ((-2 * avg f) * f x + (avg f)^2) := by
    funext x; ring
  rw [he,avg_add,avg_add,avg_scale,avg_const,variance]
  ring

def prob (P : Cube V → Prop) [DecidablePred P] : ℝ :=
  avg fun x => if P x then 1 else 0

theorem variance_controls_event (f : Cube V → ℝ) (t : ℝ) (ht : 0 < t)
    (P : Cube V → Prop) [DecidablePred P] (hP : ∀ x, P x → t ≤ |f x - avg f|) :
    prob P ≤ variance f / t^2 := by
  have hp : 0 < t^2 := pow_pos ht _
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm,prob,← avg_scale, ← centered_square]
  apply average_mono
  intro x
  by_cases h : P x
  · simp only [if_pos h,mul_one]
    calc
      _ ≤ |f x - avg f|^2 := by
        have hm := hP x h
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) (add_nonneg ht.le (abs_nonneg (f x-avg f)))]
      _ = _ := sq_abs _
  · simp [h,sq_nonneg]

theorem threshold_null (f : Cube V → ℝ) (t : ℝ) (ht : 0 < t) (hnull : avg f = 0) :
    prob (fun x => t ≤ f x) ≤ variance f / t^2 :=
  variance_controls_event f t ht _ (fun x hx => by
    rw [hnull,sub_zero]
    exact hx.trans (le_abs_self _))

theorem threshold_alternative (f : Cube V → ℝ) (t delta : ℝ) (ht : t < delta)
    (ha : delta ≤ avg f) :
    prob (fun x => f x < t) ≤ variance f / (delta-t)^2 :=
  variance_controls_event f (delta-t) (sub_pos.mpr ht) _ (fun x hx => by
    have hh : delta - t ≤ -(f x - avg f) := by linarith
    exact hh.trans (neg_le_abs _))

#print axioms Spillover.threshold_null
#print axioms Spillover.threshold_alternative
end Spillover
