import SingleColumns

namespace ExactFull.Single
open SingleOrientation TriangleLocal
attribute [local irreducible] masks

def triples : List (List ℕ) := (List.range 7).flatMap fun a =>
  (List.range 7).flatMap fun b => (List.range 7).filterMap fun c =>
    if a<b ∧ b<c then some [a,b,c] else none
def fourSets : List (List ℕ) := (List.range 7).flatMap fun a =>
  (List.range 7).flatMap fun b => (List.range 7).flatMap fun c =>
    (List.range 7).filterMap fun d =>
      if a<b ∧ b<c ∧ c<d then some [a,b,c,d] else none

theorem triples_exact : labels = triples := by decide +kernel
theorem complements_exact : (List.ofFn co).reverse = fourSets := by decide +kernel

def meaningCheck (a : ℕ) : Bool :=
  let A : Idx := ⟨a%35,by omega⟩
  let l := labels[a]!
  (bid A false == TriangleCycle.cycleMask l[0]! l[1]! l[2]!) &&
  (bid A true == TriangleCycle.cycleMask l[0]! l[2]! l[1]!) &&
  (List.range 4).all (fun i =>
    labels[(neigh A ⟨i%4,by omega⟩).val]! == (co A).erase (co A)[i]!)

theorem meaningChecked : ∀ a ∈ List.range 35, meaningCheck a=true :=
  all_check (by decide +kernel)

theorem bid_forward (a : Idx) :
    bid a false = TriangleCycle.cycleMask ((labels[a.val]!)[0]!) ((labels[a.val]!)[1]!) ((labels[a.val]!)[2]!) := by
  have h := meaningChecked a.val (List.mem_range.mpr a.isLt)
  simp only [meaningCheck,Nat.mod_eq_of_lt a.isLt,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1

theorem bid_backward (a : Idx) :
    bid a true = TriangleCycle.cycleMask ((labels[a.val]!)[0]!) ((labels[a.val]!)[2]!) ((labels[a.val]!)[1]!) := by
  have h := meaningChecked a.val (List.mem_range.mpr a.isLt)
  simp only [meaningCheck,Nat.mod_eq_of_lt a.isLt,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.2

theorem neighbor_is_face (a : Idx) (i : Fin 4) :
    labels[(signed.neighbour a i).val]! = (co a).erase (co a)[i.val]! := by
  have h := meaningChecked a.val (List.mem_range.mpr a.isLt)
  simp only [meaningCheck,Nat.mod_eq_of_lt a.isLt,Bool.and_eq_true] at h
  have hh := List.all_eq_true.mp h.2 i.val (List.mem_range.mpr i.isLt)
  simpa only [Nat.mod_eq_of_lt i.isLt,beq_iff_eq] using hh

end ExactFull.Single
#print axioms ExactFull.Single.bid_forward
#print axioms ExactFull.Single.neighbor_is_face
