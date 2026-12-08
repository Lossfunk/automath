import LocalPolicy

open Finset
noncomputable section
namespace MixedPaging
open AutoMath.PassivePaging

structure Branches (State : Type) where
  choices : Finset ℕ
  transition : ℕ → State
  miss : ℝ
  nonempty : 0 < choices.card

def run {State Action : Type} (step : Action → State → Branches State) :
    List Action → State → ℝ
  | [], _ => 0
  | a::xs, s =>
    let B := step a s
    B.miss+av B.choices (fun q => run step xs (B.transition q))

/-- Local inequalities telescope for every valid concrete branch, so
adaptively encountered states need not be independent of eviction coins. -/
theorem finite_run_budget {State Action : Type}
    (step : Action → State → Branches State)
    (V : List Action → State → ℝ) (admissible : List Action → State → Prop)
    (h₀ : ∀ s, admissible [] s → 0 ≤ V [] s)
    (hstep : ∀ a xs s, admissible (a::xs) s →
      let B := step a s
      (∀ q ∈ B.choices, admissible xs (B.transition q)) ∧
      B.miss + av B.choices (fun q => V xs (B.transition q)) ≤ V (a::xs) s)
    (xs : List Action) (s : State) (hs : admissible xs s) :
    run step xs s ≤ V xs s := by
  induction xs generalizing s with
  | nil => exact h₀ s hs
  | cons a xs ih =>
    obtain ⟨hnext,hB⟩ := hstep a xs s hs
    unfold run
    exact (add_le_add_left
      (av_mono _ _ _ (fun q hq => ih _ (hnext q hq))) _).trans hB

def put (modeAt : ℕ → Mode) (x : ℕ) (m : Mode) : ℕ → Mode :=
  fun j => if j=x then m else modeAt j

def holesCredit (c b : ℕ) (H : Finset ℕ) (modeAt : ℕ → Mode) : ℝ :=
  ∑ q ∈ H, credit c b q (modeAt q)

lemma holesCredit_put (c b : ℕ) (H : Finset ℕ) (modeAt : ℕ → Mode)
    (x : ℕ) (m : Mode) (hx : x∉H) :
    holesCredit c b (insert x H) (put modeAt x m) =
      holesCredit c b H modeAt + credit c b x m := by
  simp only [holesCredit,sum_insert hx,put,if_pos]
  rw [add_comm]
  congr 1
  exact sum_congr rfl (fun y hy => by
    have h : y≠x := fun h=>hx (h ▸ hy)
    simp [h])

lemma holesCredit_erase (c b : ℕ) (H : Finset ℕ) (modeAt : ℕ → Mode)
    (x : ℕ) (hx : x∈H) :
    holesCredit c b (H.erase x) modeAt = holesCredit c b H modeAt -
      credit c b x (modeAt x) := by
  have hh := sum_erase_add H (fun q => credit c b q (modeAt q)) hx
  unfold holesCredit
  linarith

#print axioms finite_run_budget
#print axioms holesCredit_put
#print axioms holesCredit_erase
end MixedPaging
