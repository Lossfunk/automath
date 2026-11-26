import BalancedChildren
import DyadicCompactor
import Mathlib.Algebra.BigOperators.Intervals

namespace CompatibleCompactor

open DyadicCompactor
open scoped BigOperators
variable {A : Type*} [LinearOrder A]

inductive Tree (A : Type*) where
  | leaf : A → Tree A
  | merge : Tree A → Tree A → Tree A

def Tree.input : Tree A → List A
  | .leaf a => [a]
  | .merge l r => l.input ++ r.input

def half (x : List A) : List A :=
  match x with
  | _::b::t => b :: half t
  | _ => []

def sorted (x : List A) : List A := x.mergeSort (fun a b => decide (a ≤ b))

omit [LinearOrder A] in
theorem half_flatten (x : List (A×A)) : half (flattenPairs x) = pickRight x := by
  induction x with
  | nil => rfl
  | cons p z ih => simp [half,flattenPairs,pickRight,ih]

/-- The two allowed cases of a merge in the witness: a quiet concatenation
of same-level states, or exactly one full block followed by a promotion. -/
inductive Runs (B : ℕ → ℕ) : Tree A → ℕ → List A → Prop
  | leaf (x : A) : Runs B (.leaf x) 0 [x]
  | quiet {T U h x y} : Runs B T h x → Runs B U h y →
      (x ++ y).length < 2*B h → Runs B (.merge T U) h (x++y)
  | compact {T U h x y} : Runs B T h x → Runs B U h y →
      (x++y).length = 2*B h → B h < 2*B (h+1) →
      Runs B (.merge T U) (h+1) (half (sorted (x++y)))

theorem plainRank_perm (q : A) {u v : List A} (hp : u.Perm v) :
    plainRank q u = plainRank q v := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [plainRank,ih]
  | swap a b _ => simp [plainRank,Nat.add_comm,Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem exact_compact (q : A) {n : ℕ} {x : List A} (hx : x.length = 2*n) :
    (half (sorted x)).length = n ∧
      plainRank q (half (sorted x)) = plainRank q x / 2 := by
  have hp : (sorted x).Perm x := List.mergeSort_perm x _
  have hs : (sorted x).Pairwise (· ≤ ·) := List.sorted_mergeSort' (· ≤ ·) x
  obtain ⟨pairs, ho, hf, hn⟩ := pairs_of_sorted _ hs (hp.length_eq.trans hx)
  have hRank := pair_compaction_rank q pairs ho
  have hrs := plainRank_perm q hp
  rw [← hf] at hrs
  rw [← hf,half_flatten]
  constructor
  · simpa [pickRight] using hn
  · omega

/-- Every constructed state is normal (all its records are at one level)
and has the exact represented mass. -/
theorem runs_mass (B : ℕ → ℕ) (pos : ∀ h, 0 < B h) {T : Tree A} {h x}
    (r : Runs B T h x) :
    x.length < 2 * B h ∧ T.input.length = 2^h * x.length := by
  induction r with
  | leaf x =>
    constructor
    · simp; have := pos 0; omega
    · simp [Tree.input]
  | quiet _ _ h ia ib =>
    refine ⟨h,?_⟩
    simp [Tree.input,ia.2,ib.2,Nat.mul_add]
  | @compact T U h x y _ _ he hn ia ib =>
    have hc := (exact_compact (x.headD (y.headD (Classical.choice (by
      have : x++y ≠ [] := by intro con; have := pos h; simp [con] at he; omega
      obtain ⟨a,_⟩ := List.exists_mem_of_ne_nil _ this
      exact ⟨a⟩)))) he).1
    refine ⟨hc ▸ hn,?_⟩
    simp only [Tree.input,List.length_append, hc, ia.2, ib.2, pow_succ]
    rw [← Nat.mul_add, ← List.length_append, he]
    ac_rfl

#print axioms exact_compact
#print axioms runs_mass

end CompatibleCompactor
