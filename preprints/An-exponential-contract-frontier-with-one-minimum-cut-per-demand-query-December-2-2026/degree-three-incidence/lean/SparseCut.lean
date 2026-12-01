import SparseWinner

open scoped BigOperators
namespace BipartiteContracts.Sparse
open Model (bit)

def flip (s : State n) : State n := fun a => if side a then s a else !(s a)

theorem flip_twice (s : State n) : flip (flip s) = s := by
  funext a
  simp only [flip]
  split <;> simp_all

def leftEnd (e : Element n) : Action n :=
  if side (endpoints e).1 then (endpoints e).2 else (endpoints e).1

def rightEnd (e : Element n) : Action n :=
  if side (endpoints e).1 then (endpoints e).1 else (endpoints e).2

/-- Doubled crossing capacities: an internal edge plus two terminal edges for
each shared element, or one terminal edge for a singleton. -/
noncomputable def cutEdges (m : Model n) (H : ℚ) (e : Element n) (s : State n) : ℚ :=
  let w := elementWeight m H e
  if (endpoints e).1 = (endpoints e).2 then
    2*w* (if side (endpoints e).1 then bit (!(s (endpoints e).1)) else bit (s (endpoints e).1))
  else
    w * (bit (Bool.xor (s (leftEnd e)) (s (rightEnd e))) +
      bit (s (leftEnd e)) + bit (!(s (rightEnd e))))

noncomputable def sharedMass (m : Model n) (H : ℚ) : ℚ :=
  ∑ e : Element n, if (endpoints e).1 = (endpoints e).2 then 0 else elementWeight m H e

noncomputable def totalWeight (m : Model n) (H : ℚ) : ℚ :=
  ∑ e : Element n, elementWeight m H e

noncomputable def cut (m : Model n) (H t : ℚ) (s : State n) : ℚ :=
  (∑ a : Action n, 2*t*actionCost m H a *
    (if side a then bit (s a) else bit (!(s a)))) +
    ∑ e : Element n, cutEdges m H e s

theorem edge_flip (m : Model n) (H : ℚ) (z : State n) (e : Element n) :
    cutEdges m H e (flip z) =
      2 * (elementWeight m H e - elementWeight m H e * bit (covered z e)) +
      (if (endpoints e).1 = (endpoints e).2 then 0 else elementWeight m H e) := by
  classical
  let a := (endpoints e).1
  let b := (endpoints e).2
  let w := elementWeight m H e
  change (if a=b then 2*w*(if side a then bit (!(flip z a)) else bit (flip z a))
    else w * (bit (Bool.xor (flip z (leftEnd e)) (flip z (rightEnd e))) +
      bit (flip z (leftEnd e)) + bit (!(flip z (rightEnd e))))) =
      2*(w-w*bit (z a || z b))+(if a=b then 0 else w)
  by_cases h : a=b
  · simp only [h,if_true,Bool.or_self,flip,add_zero]
    cases hsb : side b <;> cases hz : z b <;> simp [hsb,hz,bit] <;> ring
  · have hs : side a ≠ side b := (endpoints_bipartite e).resolve_left h
    rw [if_neg h,if_neg h]
    change w * (bit (Bool.xor (flip z (if side a then b else a)) (flip z (if side a then a else b))) +
      bit (flip z (if side a then b else a)) + bit (!(flip z (if side a then a else b)))) =
      2*(w-w*bit (z a || z b))+w
    cases ha : side a <;> cases hb : side b <;> try (simp [ha,hb] at hs) <;>
      (cases hza : z a) <;> (cases hzb : z b) <;>
      simp [flip,ha,hb,hza,hzb,bit,Bool.xor] <;> ring

theorem cut_identity (m : Model n) (H t : ℚ) (z : State n) :
    cut m H t (flip z) = 2*totalWeight m H + sharedMass m H - 2*utility m H t z := by
  unfold cut totalWeight sharedMass utility coverage expense
  have h (a : Action n) : (if side a then bit (flip z a) else bit (!(flip z a))) = bit (z a) := by
    simp only [flip]; split <;> simp_all
  simp only [h,edge_flip,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]
  ring

theorem cut_strict (n : ℕ) (x : Fin n → Bool) :
    ∀ s : State n, s ≠ flip (witness n x) →
      cut (Model.family n) (penalty (Model.family n)) (Model.time x) (flip (witness n x)) <
      cut (Model.family n) (penalty (Model.family n)) (Model.time x) s := by
  intro s hs
  have h : flip s ≠ witness n x := by
    intro h
    apply hs
    rw [← h, flip_twice]
  have hw := witness_strict n x (flip s) h
  conv_rhs => rw [← flip_twice s]
  rw [cut_identity,cut_identity]
  linarith only [hw]

theorem cut_witness_injective (n : ℕ) : Function.Injective (fun x => flip (witness n x)) := by
  intro x y he
  apply witness_injective n
  simpa only [flip_twice] using congrArg flip he

end BipartiteContracts.Sparse
#print axioms BipartiteContracts.Sparse.cut_identity
#print axioms BipartiteContracts.Sparse.cut_strict
#print axioms BipartiteContracts.Sparse.cut_witness_injective
