import StoppedTrace

namespace Stratified
variable {I X : Type*} [DecidableEq I] [DecidableEq X]
variable [DecidableEq (State I X)]

structure BasisScheme (I X : Type*) [DecidableEq I] [DecidableEq X] where
  basis : State I X → State I X
  subset : ∀ S i,basis S i ⊆ S i
  stable : ∀ S i x, x∈S i → x∉basis S i → basis (delete S i x)=basis S

namespace BasisScheme
variable (B : BasisScheme I X)

def updateSignal : Sensor I X Bool :=
  fun S i x => decide (B.basis (delete S i x) ≠ B.basis S)

theorem signal_exact (S : State I X) (i : I) (x : X) (hx : x∈S i) :
    B.updateSignal S i x=true ↔ x∈B.basis S i := by
  unfold updateSignal
  rw [decide_eq_true_eq]
  constructor
  · intro he
    by_contra hnot
    exact he (B.stable S i x hx hnot)
  · intro hb he
    have h₁ := B.subset (delete S i x) i
    rw [he] at h₁
    exact fresh_after_delete S i x (h₁ hb)

/-- A basis's size may be an arbitrary deterministic function of all stratum counts.
In particular the theorem need not know the identities of any basis points. -/
def sized (d : (I→ℕ) → I → ℕ) : Prop :=
  ∀ S i,(B.basis S i).card=d (sizes S) i

def histogramWeight (d : (I→ℕ) → I → ℕ) (r : I→ℕ) (i : I) : Bool → ℕ
  | true => d r i
  | false => r i - d r i

theorem trueChoices (S : State I X) (i : I) :
    lastChoices B.updateSignal S i true = B.basis S i := by
  ext x
  rw [lastChoices,Finset.mem_filter]
  exact ⟨fun hx => (B.signal_exact _ _ _ hx.1).mp hx.2,
    fun hx => ⟨B.subset _ _ hx,(B.signal_exact _ _ _ (B.subset _ _ hx)).mpr hx⟩⟩

theorem falseChoices (S : State I X) (i : I) :
    lastChoices B.updateSignal S i false = S i \ B.basis S i := by
  ext x
  rw [lastChoices,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,fun h => Bool.noConfusion ((B.signal_exact _ _ _ h₁).mpr h |>.symm.trans h₂)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,Bool.eq_false_iff.mpr (fun h => h₂ ((B.signal_exact _ _ _ h₁).mp h))⟩

theorem update_histogram (d : (I→ℕ) → I → ℕ) (hd : B.sized d) :
    histogram B.updateSignal (histogramWeight d) := by
  intro S i k
  cases k
  · rw [B.falseChoices,Finset.card_sdiff (B.subset _ _),hd]
    rfl
  · rw [B.trueChoices,hd]
    rfl

theorem basis_stopped_event (d : (I→ℕ) → I → ℕ) (hd : B.sized d)
    (p : List (Step I Bool)) (ss : Finset (State I X)) (r : I→ℕ)
    (hr : supportedAt ss r) (event : State I X → Prop) [DecidablePred event] :
    ((worlds B.updateSignal p ss).filter (fun z => event z.1)).card * ss.card =
      (ss.filter event).card * (worlds B.updateSignal p ss).card :=
  stopped_event_ratio B.updateSignal _ (B.update_histogram d hd) p ss r hr event

end BasisScheme
end Stratified
#print axioms Stratified.BasisScheme.basis_stopped_event
