import LocalPolicy

open Finset
noncomputable section
namespace MixedPaging

/-- Existence of deterministic greedy selection using only resident reports.
The proof also permits any tie-break on the maximizers. -/
def maxReport (S : Finset ℕ) (P : Reports) : Choice S P := by
  classical
  let H := present S P
  by_cases hn : H.Nonempty
  · let V := H.image (fun q=>(P q).getD 0)
    have hv : V.Nonempty := hn.image _
    let b := V.max' hv
    have hb : b∈V := max'_mem V hv
    have hx : ∃ q∈H, (P q).getD 0=b := mem_image.mp hb
    let q := Classical.choose hx
    have hq := Classical.choose_spec hx
    refine ⟨some q,?_,by simp⟩
    intro j hj
    have he : q=j := Option.some.inj hj
    subst j
    refine ⟨(mem_filter.mp hq.1).1,?_⟩
    intro i hi t ht
    have hvi : t∈V := mem_image.mpr ⟨i, mem_filter.mpr ⟨hi,by simp [ht]⟩,by simp [ht]⟩
    have htMax : t≤b := le_max' _ _ hvi
    have hs := (mem_filter.mp hq.1).2
    change (P q).isSome=true at hs
    cases hP : P q with
    | none => simp [hP] at hs
    | some u =>
      have hh : u=b := by
        have hh0 : (P q).getD 0=b := hq.2
        rw [hP] at hh0
        exact hh0
      exact ⟨u,rfl,hh ▸ htMax⟩
  · refine ⟨none,by simp,?_⟩
    intro _ q hq
    cases h : P q with
    | none => rfl
    | some t => exact False.elim (hn ⟨q,mem_filter.mpr ⟨hq,by simp [h]⟩⟩)

#print axioms maxReport
end MixedPaging
