import PolicyHinges
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic

noncomputable section
namespace UniformPolicy
open PairedDiscordance

inductive Query (T O Y : Type) where
  | pure : Y → Query T O Y
  | ask : T → (O → Query T O Y) → Query T O Y

namespace Query
variable {T O Y Z : Type}

def bind : Query T O Y → (Y → Query T O Z) → Query T O Z
  | .pure y, f => f y
  | .ask t next, f => .ask t (fun o => (next o).bind f)

def cut : Query T O Y → ℕ → Query T O (Option Y)
  | .pure y, _ => .pure (some y)
  | .ask _ _, 0 => .pure none
  | .ask t next, b+1 => .ask t (fun o => (next o).cut b)

def run (oracle : ℕ→T→O) : Query T O Y → ℕ → ℕ × Y
  | .pure y, i => (0,y)
  | .ask t next, i =>
    let r := (next (oracle i t)).run oracle (i+1)
    (r.1+1,r.2)

theorem run_cut (oracle : ℕ→T→O) (p : Query T O Y) (i b : ℕ) :
    (p.cut b).run oracle i =
      (min (p.run oracle i).1 b,
       if (p.run oracle i).1≤b then some (p.run oracle i).2 else none) := by
  induction p generalizing i b with
  | pure y => simp [cut,run]
  | ask t next ih =>
    cases b with
    | zero => simp [cut,run]
    | succ b =>
      simp only [cut,run,ih,Nat.succ_le_succ_iff]
      congr 1
      omega

theorem run_bind (oracle : ℕ→T→O) (p : Query T O Y) (f : Y→Query T O Z) (i : ℕ) :
    (p.bind f).run oracle i =
      let r := p.run oracle i
      let q := (f r.2).run oracle (i+r.1)
      (r.1+q.1,q.2) := by
  induction p generalizing i with
  | pure y => simp [bind,run]
  | ask t next ih =>
    simp only [bind,run,ih]
    have eq : i+1+((next (oracle i t)).run oracle (i+1)).1 =
        i+(((next (oracle i t)).run oracle (i+1)).1+1) := by omega
    rw [eq]
    congr 1
    omega

theorem run_cut_capped (oracle : ℕ→T→O) (p : Query T O Y) (i b : ℕ) :
    ((p.cut b).run oracle i).1 ≤ b := by
  rw [run_cut]
  exact min_le_right _ _

end Query

abbrev SignedPair := Fin 4 × Fin 4
abbrev Totals := ℝ × ℝ

def addTotals (x y : Totals) : Totals := (x.1+y.1,x.2+y.2)
def zeroTotals : Totals := (0,0)
def signOutcome (o : Fin 4) : ℝ := if o=0 then 1 else if o=1 then -1 else 0
def observe (o : SignedPair) : Totals := (signOutcome o.1,signOutcome o.2)
def nonzeroPair (o : SignedPair) : ℕ := if observe o=zeroTotals then 0 else 1

def batch {T : Type} (i : T) : ℕ → Query T SignedPair Totals
  | 0 => .pure zeroTotals
  | n+1 => .ask i fun o => (batch i n).bind fun x => .pure (addTotals (observe o) x)

def pilot {T : Type} (i : T) : ℕ → Query T SignedPair ℕ
  | 0 => .pure 0
  | n+1 => .ask i fun o => (pilot i n).bind fun k => .pure (nonzeroPair o+k)

def denomMix (b : ℕ) (v : Totals) (t : ℝ) : ℝ :=
  mix t (v.1/(b:ℝ)) (v.2/(b:ℝ))

def condBatch (m k : ℕ) := m*(k+1)

def vectorLevel {T : Type} (i : T) (origin Δ : ℝ) (m : ℕ) :
    ℕ → Query T SignedPair (ℝ → ℝ)
  | 0 => (pilot i m).bind fun k =>
    let b := condBatch m k
    (batch i b).bind fun x => .pure (fun t => smoothed origin Δ (denomMix b x t))
  | u+1 => (pilot i m).bind fun k =>
    let b := condBatch m k*2^u
    (batch i b).bind fun x =>
    (batch i b).bind fun y => .pure (fun t => correction origin Δ (denomMix b x t) (denomMix b y t))

variable {T : Type}

theorem batch_depth (oracle : ℕ→T→SignedPair) (i : T) (j n : ℕ) :
    ((batch i n).run oracle j).1 = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [batch, Query.run, Query.run_bind, ih]

theorem pilot_depth (oracle : ℕ→T→SignedPair) (i : T) (j n : ℕ) :
    ((pilot i n).run oracle j).1 = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [pilot, Query.run, Query.run_bind, ih]

theorem vectorLevel_depth (oracle : ℕ→T→SignedPair) (i : T) (j m l : ℕ)
    (origin Δ : ℝ) :
    ((vectorLevel i origin Δ m l).run oracle j).1 =
      m + 2^l * condBatch m (((pilot i m).run oracle j).2) := by
  cases l with
  | zero => simp [vectorLevel,Query.run,Query.run_bind,pilot_depth,batch_depth]
  | succ l =>
    simp [vectorLevel,Query.run,Query.run_bind,pilot_depth,batch_depth,pow_succ]
    ring

end UniformPolicy
#print axioms UniformPolicy.Query.run_cut
#print axioms UniformPolicy.vectorLevel_depth
