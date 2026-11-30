import BlockStream
import Regime

namespace FractionalSplits.Randomized
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- The scanner consumes data in chronological order; our list descriptions
are newest-first to make the suffix-counter invariant recursive. -/
def finalCut {I Ω State : Type*} (init : Ω → State)
    (step : Ω → State → Fin 3 × I → State) (answer : Ω → State → Bool)
    (ys : List (Fin 3 × I)) (ω : Ω) : Bool :=
  answer ω (ys.reverse.foldl (step ω) (init ω))

/-- One-way communication protocol built from any one-pass optimizer on the
three-level alphabet. Its message has exactly the type of the streaming state. -/
theorem stream_to_gap_hamming {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (hd : 0 < d) {ε : ℝ}
    (hε : ε < 2*Real.log 2/(9*Real.sqrt ((2*(d:ℝ))*Real.log (6*(d:ℝ)))))
    (init : Ω → State) (step : Ω → State → Fin 3 × Labels d → State)
    (answer : Ω → State → Bool) (x y : Bits d)
    (hnear : (d:ℝ)+Real.sqrt (2*(d:ℝ)) ≤ (hammingDist x y:ℝ) ∨
       (hammingDist x y:ℝ) ≤ (d:ℝ)-Real.sqrt (2*(d:ℝ))) :
    let encode := fun ω => (prefixBlock d x).reverse.foldl (step ω) (init ω)
    let decode := fun (state : State) ω =>
      answer ω ((suffixBlocks d y).reverse.foldl (step ω) state)
    μ {ω | decode (encode ω) ω ≠ decide ((hammingDist x y:ℝ) < d)} ≤
      μ {ω | ∃ c, actualLoss (gadget d x y) c + ε <
        actualLoss (gadget d x y) (finalCut init step answer (gadget d x y) ω)} := by
  simp only [exact_gadget_loss hd,finalCut]
  simp only [gadget,List.reverse_append,List.foldl_append]
  exact gap_hamming_handoff μ hd hε
    (fun x ω => (prefixBlock d x).reverse.foldl (step ω) (init ω))
    (fun state y ω => answer ω ((suffixBlocks d y).reverse.foldl (step ω) state))
    x y hnear

#print axioms stream_to_gap_hamming
end
end FractionalSplits.Randomized
