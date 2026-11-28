import FlagLeak

noncomputable section
open scoped BigOperators
namespace Leaderboard

def productWeight {I : Type*} {A : I → Type*} [Fintype I] (w : ∀ i, A i → ℝ)
    (x : ∀ i, A i) : ℝ := ∏ i, w i (x i)

theorem productWeight_sum {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (A i)] (w : ∀ i, A i → ℝ) :
    (∑ x, productWeight w x) = ∏ i, ∑ a, w i a := by
  exact (Fintype.prod_sum w).symm

theorem productWeight_nonneg {I : Type*} {A : I → Type*} [Fintype I]
    (w : ∀ i, A i → ℝ) (hw : ∀ i a, 0 ≤ w i a) (x : ∀ i, A i) : 0 ≤ productWeight w x :=
  Finset.prod_nonneg fun i _ => hw i (x i)

theorem product_eventMass {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (A i)] (w : ∀ i, A i → ℝ) (e : ∀ i, A i → Prop) :
    eventMass (productWeight w) (fun x => ∀ i, e i (x i)) = ∏ i, eventMass (w i) (e i) := by
  classical
  unfold eventMass
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : ∀ i, e i (x i)
  · simp [he, productWeight]
  · rw [if_neg he]
    push_neg at he
    obtain ⟨i, hi⟩ := he
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

theorem product_event_transport {I : Type*} {A B : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (w : ∀ i, A i → ℝ) (v : ∀ i, B i → ℝ) (e : ∀ i, A i → Prop) (f : ∀ i, B i → Prop)
    (h : ∀ i, eventMass (w i) (e i) = eventMass (v i) (f i)) :
    eventMass (productWeight w) (fun x => ∀ i, e i (x i)) =
      eventMass (productWeight v) (fun x => ∀ i, f i (x i)) := by
  rw [product_eventMass, product_eventMass]
  simp only [h]

end Leaderboard

#print axioms Leaderboard.product_event_transport
