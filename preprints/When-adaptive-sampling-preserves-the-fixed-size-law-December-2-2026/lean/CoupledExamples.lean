import SelectiveLaw
import Mathlib.Data.Fintype.Powerset

set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace Stratified.Examples
abbrev I := Fin 2
abbrev X := Fin 3
abbrev S := State I X

def anchor (s : S) : Nat :=
  if 2 ∈ s 0 then 2 else if 1∈s 0 then 1 else 0

def rank (coupled : Bool) (s : S) (i : I) (x : X) : Nat :=
  if i=0 ∨ coupled=false then x.val else (x.val+3-anchor s)%3

def b (coupled : Bool) (s : S) (i : I) : Finset X :=
  (s i).filter (fun x=>∀ y∈s i, rank coupled s i y≤rank coupled s i x)

def accept (coupled : Bool) (s : S) (i : I) : Finset X :=
  Finset.univ.filter (fun x=>∃ y∈s i, rank coupled s i x≤rank coupled s i y)

theorem stable_table : ∀ c : Bool, ∀ s : S, ∀ i : I, ∀ x : X,
    x∈s i → x∉b c s i → b c (delete s i x)=b c s := by decide +kernel

def scheme (c : Bool) : BasisScheme I X where
  basis := b c
  subset s i := Finset.filter_subset .. 
  stable := stable_table c

def profile (r : I→ℕ) (i : I) : ℕ := min 1 (r i)

theorem stable_shape : ∀ c : Bool,(scheme c).sized profile := by
  unfold BasisScheme.sized
  decide +kernel

theorem accepts_table : ∀ c : Bool,∀ s t : S, inside s t →
    (inside (gap t s) (accept c s) ↔ inside (b c t) s) := by
  unfold inside
  decide +kernel

theorem proj (c : Bool) : projective (scheme c) (accept c) := accepts_table c

def small0 : S := fun i => if i=0 then {0} else {0,1}
def small1 : S := fun i => if i=0 then {1} else {0,1}

theorem really_coupled :
    small0 1=small1 1 ∧ (scheme true).basis small0 1≠(scheme true).basis small1 1 := by
  decide +kernel

def pop : S := fun _ => Finset.univ
def finish : I→ℕ := fun _ => 2
def bothAccept : I→ℕ := fun _ => 1
def trace0 : List (Step I Bool) := [(1,true),(0,false)]
def trace1 : List (Step I Bool) := [(0,true),(1,false)]

/-- Four of nine equally probable endpoints pass both remaining validations,
even for the coupled procedure and a selective trace. -/
theorem coupled_mass : traceCountMass (scheme true) (accept true) pop trace0 finish bothAccept = 1/9 ∧
    traceMass (scheme true) pop trace0 finish = 1/4 := by decide +kernel

theorem scalar_reference_mass :
    traceCountMass (scheme false) (accept false) pop trace1 finish bothAccept=1/9 ∧
    traceMass (scheme false) pop trace1 finish=1/4 := by decide +kernel

-- The route changes stratum depending on the first outcome, and can then stop.
def policy : Policy I Bool
  | [] => some 0
  | [(_,true)] => some 0
  | [(_,false)] => some 1
  | _ => none

theorem trace0_matches_policy : stops policy trace0 := by simp [stops,follows,policy,trace0]

namespace Negative
abbrev Y := Fin 2
abbrev T := State I Y

def rawRank (i : I) (x : Y) : Nat :=
  if i=0 then x.val+1 else if x=0 then 0 else 3

def best (S : T) (i : I) : Finset Y :=
  (S i).filter (fun x=>∀ j : I, ∀ y∈S j, rawRank j y≤rawRank i x)

theorem stable_pooled : ∀ S : T, ∀ i : I, ∀ x : Y, x∈S i → x∉best S i →
    best (delete S i x)=best S := by decide +kernel

def pooled : BasisScheme I Y where
  basis := best
  subset _ _ := Finset.filter_subset ..
  stable := stable_pooled

theorem constant_total : ∀ S : T,
    (best S 0).card+(best S 1).card = min 1 ((S 0).card+(S 1).card) := by decide +kernel

def low : T := fun i=>if i=0 then {0,1} else {0}
def high : T := fun i=>if i=0 then {0,1} else {1}
def bit : List (Step I Bool) := [(0,true)]

theorem trace_bias : sizes low=sizes high ∧
    (histories pooled.updateSignal bit low).card=1 ∧
    (histories pooled.updateSignal bit high).card=0 := by decide +kernel

theorem total_not_profile : ¬ ∃ w, histogram pooled.updateSignal w := by
  rintro ⟨w,hw⟩
  have he := fixed_trace_uniform pooled.updateSignal w hw bit low high trace_bias.1
  rw [trace_bias.2.1,trace_bias.2.2] at he
  omega
end Negative
end Stratified.Examples
#print axioms Stratified.Examples.proj
#print axioms Stratified.Examples.coupled_mass
#print axioms Stratified.Examples.Negative.total_not_profile
