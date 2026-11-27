import PhaseZero
open Filter Set MeasureTheory
open scoped Topology BigOperators ENNReal
namespace FlintHills

noncomputable def phaseConstant (β s t : ℝ) : ℝ := by
  classical
  let B := Int.fract β
  exact if B=0 then ⨆ N,sinePrefixConstant s t N else ⨆ N,phasePrefixConstant B s t N

theorem phaseScaled_zero (s t : ℝ) :
    phaseScaledFullTail 0 s t = scaledFullTail s t := by
  funext u
  simp only [phaseScaledFullTail,scaledFullTail,phaseFull,sineFull,phaseTerm,sineTerm,sub_zero]

theorem phase_fractional_tail (β s t : ℝ) :
    phaseScaledFullTail (Int.fract β) s t = phaseScaledFullTail β s t :=
  scaledTail_mod_phase β s t (Int.floor β)

theorem phase_fract_mem {β : ℝ} (h : Int.fract β≠0) :
    Int.fract β∈Ioo (0:ℝ) 1 :=
  ⟨lt_of_le_of_ne (Int.fract_nonneg _) h.symm,Int.fract_lt_one _⟩

theorem phase_tail_every_shift {s t : ℝ} (ht : 1<t) (hst : t<s) (β : ℝ) :
    Tendsto (phaseScaledFullTail β s t) atTop (𝓝 (phaseConstant β s t)) := by
  classical
  rw [← phase_fractional_tail]
  unfold phaseConstant
  dsimp only
  by_cases heq : Int.fract β=0
  · rw [if_pos heq,heq,phaseScaled_zero]
    exact sine_infinite_tail ht hst
  · rw [if_neg heq]
    exact phase_infinite_tail (phase_fract_mem heq) ht hst

theorem rational_strictly_smaller {s t β : ℝ} (ht : 1<t) (hst : t<s) (hβ : ¬Irrational β) :
    phaseConstant β s t < separatedConstant s t := by
  classical
  unfold phaseConstant
  dsimp only
  by_cases heq : Int.fract β=0
  · rw [if_pos heq]
    exact zero_phase_gap ht hst
  · rw [if_neg heq]
    have hR : ¬Irrational (Int.fract β) := by
      intro h
      have hr := h.add_intCast (Int.floor β)
      apply hβ
      change Irrational (β-((Int.floor β:ℤ):ℝ)+((Int.floor β:ℤ):ℝ)) at hr
      simpa only [sub_add_cancel] using hr
    exact rational_phase_gap (phase_fract_mem heq) ht hst hR

/-- Only rational phases have overlapping poles, and every overlap produces
a strictly smaller upper-tail coefficient in the summable heavy-tail regime. -/
theorem phase_dichotomy {s t : ℝ} (ht : 1<t) (hst : t<s) (β : ℝ) :
    Tendsto (phaseScaledFullTail β s t) atTop (𝓝 (phaseConstant β s t)) ∧
    (Irrational β ↔ phaseConstant β s t = separatedConstant s t) ∧
    (¬Irrational β ↔ phaseConstant β s t < separatedConstant s t) := by
  classical
  have h := phase_tail_every_shift ht hst β
  have hI (hβ : Irrational β) :=
    tendsto_nhds_unique h (phase_infinite_irr hβ ht hst)
  have hR := rational_strictly_smaller (β:=β) ht hst
  refine ⟨h,⟨hI,?_⟩,⟨hR,?_⟩⟩
  · intro he
    by_contra hn
    exact (hR hn).ne he
  · intro he hi
    exact he.ne (hI hi)

#print axioms phase_dichotomy
end FlintHills
