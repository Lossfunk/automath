import OccurrenceLaw
import Mathlib.Data.List.Count

namespace FractionalSplits.Randomized
open scoped BigOperators
variable {I : Type*} [DecidableEq I]

/-- The histogram of a block, stored newest first for the proof. -/
def hist (xs : List I) (i : I) : ℕ := xs.count i

lemma hist_cons (a : I) (xs : List I) (i : I) :
    hist (a::xs) i = hist xs i + if a = i then 1 else 0 := by
  simp [hist, List.count_cons, beq_iff_eq]

/-- A single update stores only the chosen label and its number of newer copies. -/
def advance (new : I) (state : I × ℕ) (replace : Bool) : I × ℕ :=
  if replace then (new,0) else (state.1, state.2 + if new = state.1 then 1 else 0)

/-- The occurrence map in a reverse chronological block. -/
def rankAt : (xs : List I) → Fin xs.length → Ranks (hist xs)
  | [], p => p.elim0
  | a::xs, p => Fin.cases
      ⟨a, ⟨0, by simp [hist_cons]⟩⟩
      (fun q => let r := rankAt xs q
                ⟨r.1, ⟨r.2.val + if a = r.1 then 1 else 0, by
                  rw [hist_cons]
                  exact Nat.add_lt_add_right r.2.isLt _⟩⟩) p

def recordAt (xs : List I) (p : Fin xs.length) : I × ℕ :=
  ((rankAt xs p).1,(rankAt xs p).2.val)

@[simp] lemma recordAt_new (a : I) (xs : List I) :
    recordAt (a::xs) (0 : Fin (xs.length+1)) = (a,0) := rfl

@[simp] lemma recordAt_old (a : I) (xs : List I) (p : Fin xs.length) :
    recordAt (a::xs) p.succ = advance a (recordAt xs p) false := rfl

/-- Sequential reservoir selection at the position level. -/
def nextPosition {n : ℕ} (p : Fin n) (replace : Bool) : Fin (n+1) :=
  if replace then 0 else p.succ

theorem advance_correct (a : I) (xs : List I) (p : Fin xs.length) (flip : Bool) :
    advance a (recordAt xs p) flip = recordAt (a::xs) (nextPosition p flip) := by
  cases flip <;> rfl

/-- If a size-n reservoir is already uniform, and the new independent
replacement event has probability 1/(n+1), its probabilities are uniform again.
The first entry is initialized directly. -/
theorem reservoir_uniform_step {n : ℕ} (hn : 0 < n)
    (p : Fin n → ℝ) (hp : ∀ j, p j = 1/(n:ℝ)) (j : Fin (n+1)) :
    Fin.cases (1/((n:ℝ)+1)) (fun i => (1-1/((n:ℝ)+1))*p i) j = 1/((n:ℝ)+1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine Fin.cases rfl (fun i => ?_) j
  simp only [Fin.cases_succ, hp]
  field_simp [hn'.ne', show (n:ℝ)+1 ≠ 0 by positivity]
  <;> ring

theorem rankAt_injective (xs : List I) : Function.Injective (rankAt xs) := by
  induction xs with
  | nil => intro p; exact p.elim0
  | cons a xs ih =>
    intro p q
    refine Fin.cases (motive := fun p => rankAt (a::xs) p = rankAt (a::xs) q → p = q) ?_ (fun i => ?_) p
    · refine Fin.cases (motive := fun q => rankAt (a::xs) (0 : Fin (xs.length+1)) = rankAt (a::xs) q → (0 : Fin (xs.length+1)) = q) (fun _ => rfl) (fun j h => ?_) q
      have hh : (rankAt xs j).1 = a := (congrArg Sigma.fst h).symm
      have hv := congrArg (fun v : Ranks (hist (a::xs)) => v.2.val) h
      change 0 = (rankAt xs j).2.val + if a = (rankAt xs j).1 then 1 else 0 at hv
      simp [hh] at hv
    · refine Fin.cases (motive := fun q => rankAt (a::xs) i.succ = rankAt (a::xs) q → i.succ = q) (fun h => ?_) (fun j h => ?_) q
      · have hh : (rankAt xs i).1 = a := congrArg (fun v : Ranks (hist (a::xs)) => v.1) h
        have hv := congrArg (fun v : Ranks (hist (a::xs)) => v.2.val) h
        change (rankAt xs i).2.val + (if a = (rankAt xs i).1 then 1 else 0) = 0 at hv
        simp [hh] at hv
      · apply congrArg Fin.succ
        apply ih
        have hh : (rankAt xs i).1 = (rankAt xs j).1 := congrArg (fun v : Ranks (hist (a::xs)) => v.1) h
        have hv := congrArg (fun v : Ranks (hist (a::xs)) => v.2.val) h
        change (rankAt xs i).2.val + (if a = (rankAt xs i).1 then 1 else 0) =
          (rankAt xs j).2.val + (if a = (rankAt xs j).1 then 1 else 0) at hv
        have hite : (if a = (rankAt xs i).1 then (1:ℕ) else 0) =
            (if a = (rankAt xs j).1 then 1 else 0) := by rw [hh]
        have hv' : (rankAt xs i).2.val = (rankAt xs j).2.val := by omega
        cases hi : rankAt xs i with | mk l ri =>
          cases hj : rankAt xs j with | mk r rj =>
            simp only [hi,hj] at hh
            have hvi := congrArg (fun v : Ranks (hist xs) => v.2.val) hi
            have hvj := congrArg (fun v : Ranks (hist xs) => v.2.val) hj
            subst r
            congr 1
            apply Fin.ext
            exact hvi.symm.trans (hv'.trans hvj)

theorem histogram_total [Fintype I] (xs : List I) : (∑ i, hist xs i) = xs.length := by
  induction xs with
  | nil => simp [hist]
  | cons a xs ih =>
    simp_rw [hist_cons, Finset.sum_add_distrib, ih]
    simp [Finset.sum_ite_eq', List.length_cons]

lemma ranks_card [Fintype I] (f : I → ℕ) : Fintype.card (Ranks f) = ∑ i, f i := by
  change Fintype.card (Σ i, Fin (f i)) = _
  simp [Fintype.card_sigma]

noncomputable def rankEquiv [Fintype I] (xs : List I) : Fin xs.length ≃ Ranks (hist xs) :=
  Equiv.ofBijective (rankAt xs)
    ⟨rankAt_injective xs, (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by rw [Fintype.card_fin,ranks_card,histogram_total]))).mp
        (rankAt_injective xs)⟩

#print axioms advance_correct
#print axioms reservoir_uniform_step
end FractionalSplits.Randomized
