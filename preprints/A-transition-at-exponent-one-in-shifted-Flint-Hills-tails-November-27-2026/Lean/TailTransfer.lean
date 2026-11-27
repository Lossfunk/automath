import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter
open scoped Topology

namespace FlintHills

/-- A normalized tail limit passes from finite truncations to the full sum
if upper comparison incurs a uniformly negligible normalized remainder.
The argument uses existential thresholds so does not require limsup
bounds on an a priori bounded family. -/
theorem tail_transfer
    (F : ℝ → ℝ) (A : ℕ → ℝ → ℝ) (C E : ℕ → ℝ)
    (c : ℝ) (B D : ℝ → ℝ)
    (hA : ∀ Q, Tendsto (A Q) atTop (𝓝 (C Q)))
    (hC : Tendsto C atTop (𝓝 c))
    (hE : Tendsto E atTop (𝓝 0))
    (hB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hlo : ∀ Q, ∀ᶠ x in atTop, A Q x ≤ F x)
    (hhi : ∀ η : ℝ, 0 < η → η < 1 → ∀ Q,
      ∀ᶠ x in atTop, F x ≤ B η * A Q ((1 - η) * x) + D η * E Q) :
    Tendsto F atTop (𝓝 c) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨Q, hQ⟩ := ((tendsto_order.mp hC).1 a ha).exists
    filter_upwards [(tendsto_order.mp (hA Q)).1 a hQ, hlo Q] with x hx h
    exact hx.trans_le h
  · intro b hb
    have hB' : Tendsto (fun η => B η * c) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      simpa using hB.mul_const c
    obtain ⟨η, hη, hη1, hbc⟩ :
        ∃ η : ℝ, 0 < η ∧ η < 1 ∧ B η * c < b := by
      have hpos : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
      have hone : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η < 1 :=
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
      obtain ⟨η, hηp, hηl, hηb⟩ :=
        (hpos.and (hone.and ((tendsto_order.mp hB').2 b hb))).exists
      exact ⟨η, hηp, hηl, hηb⟩
    have hlimit : Tendsto (fun Q => B η * C Q + D η * E Q) atTop (𝓝 (B η * c)) := by
      simpa using (hC.const_mul (B η)).add (hE.const_mul (D η))
    obtain ⟨Q, hQ⟩ := ((tendsto_order.mp hlimit).2 b hbc).exists
    have hscale : Tendsto (fun x : ℝ => (1 - η) * x) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (sub_pos.mpr hη1)).2 tendsto_id
    have hlim :
        Tendsto (fun x => B η * A Q ((1 - η) * x) + D η * E Q) atTop
          (𝓝 (B η * C Q + D η * E Q)) :=
      (((hA Q).comp hscale).const_mul (B η)).add_const _
    filter_upwards [hhi η hη hη1 Q, (tendsto_order.mp hlim).2 b hQ] with x hx hx'
    exact hx.trans_lt hx'

#print axioms tail_transfer

end FlintHills
