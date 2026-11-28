import Mathlib.Data.List.Basic

namespace Leaderboard

/-- A deterministic protocol with two possible answers per query. Query labels can
include the user index, so interleaving different users does not change the model. -/
inductive QueryTree (Q S : Type*)
  | leaf (output : S)
  | ask (query : Q) (no yes : QueryTree Q S)

namespace QueryTree
variable {Q R S : Type*}

def run (ans : Q → Bool) : QueryTree Q S → S
  | leaf s => s
  | ask q no yes => if ans q then run ans yes else run ans no

/-- Record the labeled query and answer at each internal node. -/
def trace (ans : Q → Bool) : QueryTree Q S → List (Q × Bool)
  | leaf _ => []
  | ask q no yes =>
    if ans q then (q,true) :: trace ans yes else (q,false) :: trace ans no

/-- Read a path as prescribed, rejecting wrong labels or wrong length. -/
inductive ValidPath [DecidableEq Q] : QueryTree Q S → List (Q × Bool) → S → Prop
  | leaf (s : S) : ValidPath (leaf s) [] s
  | no {q b₀ b₁ p s} : ValidPath b₀ p s →
      ValidPath (ask q b₀ b₁) ((q,false) :: p) s
  | yes {q b₀ b₁ p s} : ValidPath b₁ p s →
      ValidPath (ask q b₀ b₁) ((q,true) :: p) s

/-- A fixed valid root-to-leaf path is taken iff its literal answers all hold. -/
theorem trace_eq_iff [DecidableEq Q] {t : QueryTree Q S}
    {p : List (Q × Bool)} {s : S} (hv : ValidPath t p s) (ans : Q → Bool) :
    trace ans t = p ↔ ∀ qb ∈ p, ans qb.1 = qb.2 := by
  induction hv with
  | leaf s => simp [trace]
  | @no q a b p s hv ih =>
      cases he : ans q <;> simp [trace, he, ih]
  | @yes q a b p s hv ih =>
      cases he : ans q <;> simp [trace, he, ih]

theorem run_of_path [DecidableEq Q] {t : QueryTree Q S} {p : List (Q × Bool)} {s : S}
    (hv : ValidPath t p s) (ans : Q → Bool) (h : ∀ qb ∈ p, ans qb.1 = qb.2) :
    run ans t = s := by
  induction hv with
  | leaf s => rfl
  | @no q a b p s hv ih =>
      have hq := h (q,false) (by simp)
      simp [run, hq, ih (fun qb hqb => h qb (List.mem_cons_of_mem _ hqb))]
  | @yes q a b p s hv ih =>
      have hq := h (q,true) (by simp)
      simp [run, hq, ih (fun qb hqb => h qb (List.mem_cons_of_mem _ hqb))]

/-- Recode each query using only the preceding literal answers. -/
def recode (f : List (Q × Bool) → Q → R) :
    List (Q × Bool) → QueryTree Q S → QueryTree R S
  | _, leaf s => leaf s
  | pre, ask q no yes =>
    ask (f pre q) (recode f (pre ++ [(q,false)]) no) (recode f (pre ++ [(q,true)]) yes)

def recodePath (f : List (Q × Bool) → Q → R) :
    List (Q × Bool) → List (Q × Bool) → List (R × Bool)
  | _, [] => []
  | pre, (q,b) :: p => (f pre q,b) :: recodePath f (pre ++ [(q,b)]) p

theorem valid_recode [DecidableEq Q] [DecidableEq R]
    {t : QueryTree Q S} {p : List (Q × Bool)} {s : S}
    (hv : ValidPath t p s) (f : List (Q × Bool) → Q → R) (pre : List (Q × Bool)) :
    ValidPath (recode f pre t) (recodePath f pre p) s := by
  induction hv generalizing pre with
  | leaf s => exact .leaf s
  | no hv ih => exact .no (ih _)
  | yes hv ih => exact .yes (ih _)

/-- Agreement on comparisons asked on one run suffices for the other run to
follow the same path. No condition is needed on branches that were not taken. -/
theorem run_eq_of_trace_agree (t : QueryTree Q S) (a b : Q → Bool)
    (h : ∀ qb ∈ trace a t, b qb.1 = a qb.1) : run b t = run a t := by
  induction t with
  | leaf s => rfl
  | ask q no yes ihno ihyes =>
      have hq : b q = a q := h (q,a q) (by cases ha : a q <;> simp [trace, ha])
      cases ha : a q
      · simp only [run, hq, ha, Bool.false_eq_true, if_false]
        exact ihno (fun qb hqb => h qb (by simp [trace, ha, hqb]))
      · simp only [run, hq, ha, if_true]
        exact ihyes (fun qb hqb => h qb (by simp [trace, ha, hqb]))

end QueryTree
end Leaderboard

#print axioms Leaderboard.QueryTree.trace_eq_iff
#print axioms Leaderboard.QueryTree.valid_recode
