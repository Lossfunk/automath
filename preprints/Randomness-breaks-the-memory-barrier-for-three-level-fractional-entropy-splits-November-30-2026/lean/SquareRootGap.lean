import GapHamming
import Concentration

namespace FractionalSplits.Randomized
open Real MeasureTheory
open scoped ENNReal
noncomputable section

lemma gap_formula {d : ℕ} (hd : 0 < d) :
    ((2/(9*(d:ℝ)))*sqrt (2*(d:ℝ))) * ((1/2:ℝ)*log 2*(log (6*(d:ℝ)))^((1/2:ℝ)-1)) =
      (2*log 2)/(9*sqrt ((2*(d:ℝ))*log (6*(d:ℝ)))) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2d : 0 < 2*(d:ℝ) := by positivity
  have hL : 0 < log (6*(d:ℝ)) := Real.log_pos (by linarith)
  have hroot1 := Real.sqrt_pos_of_pos h2d
  have hroot2 := Real.sqrt_pos_of_pos hL
  rw [show (1/2:ℝ)-1 = -(1/2) by ring, Real.rpow_neg hL.le,
    ← Real.sqrt_eq_rpow, show sqrt ((2*(d:ℝ))*log (6*(d:ℝ))) = _ from Real.sqrt_mul h2d.le _]
  set u := sqrt (2*(d:ℝ))
  set v := sqrt (log (6*(d:ℝ)))
  have hu2 : u^2 = 2*(d:ℝ) := Real.sq_sqrt h2d.le
  field_simp [hd'.ne',hroot1.ne',hroot2.ne']
  linear_combination 18 * log 2 * v * hu2

/-- A message containing the state after block zero can simulate a randomized
two-cut algorithm. All random seeds can be public. The decoder's error set
is contained in the optimizer's additive-error failure set. -/
theorem gap_hamming_handoff {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (hd : 0 < d) {ε : ℝ}
    (hε : ε < 2*log 2/(9*sqrt ((2*(d:ℝ))*log (6*(d:ℝ)))))
    (stateAfter : Bits d → Ω → State) (suffix : State → Bits d → Ω → Bool)
    (x y : Bits d) (hi : (d:ℝ)+sqrt (2*(d:ℝ)) ≤ (hammingDist x y:ℝ) ∨
      (hammingDist x y:ℝ) ≤ (d:ℝ)-sqrt (2*(d:ℝ))) :
    μ {ω | suffix (stateAfter x ω) y ω ≠ decide ((hammingDist x y:ℝ) < d)} ≤
    μ {ω | ∃ c, loss d (1/2) x y c + ε < loss d (1/2) x y (suffix (stateAfter x ω) y ω)} := by
  have hs : 0 < sqrt (2*(d:ℝ)) := Real.sqrt_pos_of_pos (by exact_mod_cast (by omega : 0 < 2*d))
  have ht := hε
  rw [← gap_formula hd] at ht
  apply measure_mono
  intro ω hω
  by_contra hbad
  have hg (c : Bool) : loss d (1/2) x y (suffix (stateAfter x ω) y ω) ≤ loss d (1/2) x y c + ε := by
    exact le_of_not_gt (fun hc => hbad ⟨c,hc⟩)
  have hh := promised_gap_cut d hd (by norm_num : (0:ℝ) < 1/2) (by norm_num) hs ht
    x y (suffix (stateAfter x ω) y ω) hg
  apply hω
  rcases hi with h | h
  · rw [hh.2 h, decide_eq_false (by linarith)]
  · rw [hh.1 h, decide_eq_true (by linarith)]

#print axioms gap_formula
#print axioms gap_hamming_handoff
end
end FractionalSplits.Randomized
