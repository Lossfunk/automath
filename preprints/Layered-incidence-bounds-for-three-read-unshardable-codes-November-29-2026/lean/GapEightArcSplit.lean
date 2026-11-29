import GapEightCyclic5

namespace Unshardable.GapEightFour
variable {n : ℕ} [NeZero n]

def certPredicate (t : ℕ) (P : List (Fin n)) : Bool :=
  decide (3 * (t+1) + 2 ≤ 2 * ((0 :: P).flatMap cyInc).dedup.length)

def suffixCheck (P : List (Fin n)) : Bool :=
  (List.range 5).all (fun t => (P.sublistsLen t).all (certPredicate t))

def frontCheck (x : Fin n) (P : List (Fin n)) : Bool :=
  (List.range 4).all (fun t => (P.sublistsLen t).all (fun S => certPredicate (t+1) (x::S)))

set_option maxHeartbeats 0 in
theorem suffix_cons {x : Fin n} {P : List (Fin n)}
    (hP : suffixCheck P = true) (hx : frontCheck x P = true) :
    suffixCheck (x::P) = true := by
  unfold suffixCheck at hP ⊢
  unfold frontCheck at hx
  apply List.all_eq_true.mpr
  intro t ht
  have hP' := List.all_eq_true.mp hP t ht
  cases t with
  | zero => simpa only [List.sublistsLen_zero] using hP'
  | succ t =>
    have ht' : t ∈ List.range 4 := by
      have h := List.mem_range.mp ht
      exact List.mem_range.mpr (by omega)
    have hx' := List.all_eq_true.mp hx t ht'
    apply List.all_eq_true.mpr
    intro A hA
    rw [List.sublistsLen_succ_cons,List.mem_append] at hA
    rcases hA with h | h
    · exact List.all_eq_true.mp hP' A h
    · obtain ⟨B,hB,rfl⟩ := List.mem_map.mp h
      exact List.all_eq_true.mp hx' B hB

end Unshardable.GapEightFour
