import Digest
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
namespace MergeableSplit
open Finset
open scoped BigOperators
variable {h : ℕ}

theorem total_holds {R : Type*} [Fintype R] {K : ℕ}
    {x : R→Fin (2^h)} {w : R→ℕ} {c : Sparse h} (hA : holds K x w c) :
    sparseTotal c=total w := by
  obtain ⟨⟨a,_,hc⟩,_⟩ := hA
  rw [sparseTotal_eq,hc,total_counter]

theorem holds_sum {R S : Type*} [Fintype R] [Fintype S] {K : ℕ}
    {x : R→Fin (2^h)} {y : S→Fin (2^h)} {w : R→ℕ} {z : S→ℕ} {c d : Sparse h}
    (hc : holds K x w c) (hd : holds K y z d) :
    holds K (Sum.elim x y) (Sum.elim w z) (addCounts c d) := by
  obtain ⟨⟨a,ha,he⟩,hcap⟩ := hc
  obtain ⟨⟨b,hb,hf⟩,hcap'⟩ := hd
  refine ⟨⟨Sum.elim a b,?_ ,?_⟩,?_⟩
  · intro i
    rcases i with i|i
    · exact ha i
    · exact hb i
  · funext v
    simp only [addCounts_apply]
    change (c : Node h→ℕ) v + (d : Node h→ℕ) v = _
    rw [he,hf]
    unfold counter
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  · intro v hv
    simp only [addCounts_apply,Nat.mul_add,Finset.sum_add_distrib]
    exact Nat.add_le_add (hcap v hv) (hcap' v hv)

theorem holds_zero (K : ℕ) (x : PEmpty→Fin (2^h)) (w : PEmpty→ℕ) :
    holds K x w (0 : Sparse h) := by
  refine ⟨⟨PEmpty.elim,fun v=>v.elim,?_⟩,?_⟩
  · funext v
    simp [counter]
  · intro v _
    simp

theorem holds_atom (K : ℕ) (x : Fin (2^h)) (w : ℕ) :
    holds K (fun _ : Unit=>x) (fun _ : Unit=>w) (oneCount (leaf h x) w) := by
  refine ⟨⟨fun _ : Unit=>leaf h x,fun _=>leaf_ok x,?_⟩,?_⟩
  · funext v
    simp [counter,eq_comm]
  · intro v hv
    have hne : v≠leaf h x := by
      intro he
      subst v
      exact (lt_irrefl h) (by simpa [leaf,depth] using hv)
    simp [hne]

def join (K : ℕ) (c d : Sparse h) : Sparse h := normalize K (addCounts c d)
theorem joined_space (K : ℕ) (c d : Sparse h) :
    (join K c d).support.card≤4*K+1 := normalize_space _ _

theorem joined_holds {R S : Type*} [Fintype R] [Fintype S] {K : ℕ}
    {x : R→Fin (2^h)} {y : S→Fin (2^h)} {w : R→ℕ} {z : S→ℕ} {c d : Sparse h}
    (hc : holds K x w c) (hd : holds K y z d) :
    holds K (Sum.elim x y) (Sum.elim w z) (join K c d) :=
  normalize_holds (holds_sum hc hd)

inductive Input (h M : ℕ) where
  | empty
  | atom (x : Fin (2^h)) (y : Fin (M+1))
  | merge (left right : Input h M)
variable {M : ℕ}

def Input.records : Input h M→Type
  | .empty => PEmpty
  | .atom _ _ => Unit
  | .merge a b => a.records ⊕ b.records

instance Input.recordsFintype (s : Input h M) : Fintype s.records :=
  match s with
  | .empty => inferInstanceAs (Fintype PEmpty)
  | .atom _ _ => inferInstanceAs (Fintype Unit)
  | .merge a b => @instFintypeSum _ _ (recordsFintype a) (recordsFintype b)

def Input.coord : (s : Input h M) → s.records → Fin (2^h)
  | .empty => PEmpty.elim
  | .atom x _ => fun _=>x
  | .merge a b => Sum.elim a.coord b.coord

def Input.label : (s : Input h M) → s.records → Fin (M+1)
  | .empty => PEmpty.elim
  | .atom _ y => fun _=>y
  | .merge a b => Sum.elim a.label b.label

/-- The function `wt` is 1 for multiplicity and the label for first moments.
A left fold with a singleton shard is the usual insertion-only one-pass use.
A binary input tree expresses an arbitrary merge tree on disjoint shards. -/
def Input.build (K : ℕ) (wt : Fin (M+1)→ℕ) : Input h M→Sparse h
  | .empty => 0
  | .atom x y => normalize K (oneCount (leaf h x) (wt y))
  | .merge a b => join K (a.build K wt) (b.build K wt)

theorem Input.build_holds (K : ℕ) (wt : Fin (M+1)→ℕ) (s : Input h M) :
    holds K s.coord (fun i=>wt (s.label i)) (s.build K wt) := by
  induction s with
  | empty =>
    exact holds_zero K _ _
  | atom x y =>
    exact normalize_holds (holds_atom K x (wt y))
  | merge a b ha hb =>
    have h := joined_holds ha hb
    have hw : (fun i : a.records ⊕ b.records=>wt (Sum.elim a.label b.label i)) =
        Sum.elim (fun i=>wt (a.label i)) (fun i=>wt (b.label i)) := by
      funext i
      cases i <;> rfl
    change holds K (Sum.elim a.coord b.coord)
      (fun i : a.records ⊕ b.records=>wt (Sum.elim a.label b.label i))
      (join K (a.build K wt) (b.build K wt))
    rw [hw]
    exact h

theorem Input.build_space (K : ℕ) (wt : Fin (M+1)→ℕ) (s : Input h M) :
    (s.build K wt).support.card≤4*K+1 := by
  cases s with
  | empty => simp [Input.build]
  | atom x y =>
    exact normalize_space _ _
  | merge a b =>
    exact joined_space _ _ _

#print axioms Input.build_holds
#print axioms Input.build_space
end MergeableSplit
