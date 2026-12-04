import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace JobAccess
open scoped BigOperators
variable {S T K B : Type*} [DecidableEq T]

/-- Timetable arrivals under cancellations cannot precede their nominal values. -/
theorem egress_loss (nom affected walk : Prop) (good later : S → Prop)
    (hn : nom ↔ walk ∨ ∃ s, good s) (ha : affected ↔ walk ∨ ∃ s, later s)
    (h : ∀ s, later s → good s) :
    nom ∧ ¬ affected ↔ (∃ s, good s) ∧ ¬ walk ∧ ∀ s, good s → ¬ later s := by
  constructor
  · rintro ⟨a,b⟩
    have nw : ¬ walk := fun w => b (ha.mpr (Or.inl w))
    refine ⟨(hn.mp a).resolve_left nw,nw,?_⟩
    intro s _ hl
    exact b (ha.mpr (Or.inr ⟨s,hl⟩))
  · rintro ⟨⟨t,ht⟩,nw,all⟩
    refine ⟨hn.mpr (Or.inr ⟨t,ht⟩),?_⟩
    intro hb
    rcases ha.mp hb with hw | ⟨s,hs⟩
    · exact nw hw
    · exact all s (h s hs) hs

theorem anchored_losses (qualify : S → Prop) (lost : S → K → Prop)
    (x : S) (hx : qualify x) (k : K) :
    (∀ s, qualify s → lost s k) ↔ lost x k ∧ (∀ s, qualify s → lost s k) :=
  ⟨fun h => ⟨h x hx,h⟩, And.right⟩

noncomputable def keep (A : Finset T) (q : T → Prop) : Finset T :=
  @Finset.filter _ q (Classical.decPred q) A

omit [DecidableEq T] in
theorem mem_keep (A : Finset T) (p : T → Prop) (t : T) :
    t ∈ keep A p ↔ t ∈ A ∧ p t := by
  simp only [keep, Finset.mem_filter]

theorem loss_partition (A : Finset T) (nom affected : T → Prop)
    (h : ∀ t, affected t → nom t) :
    (keep A affected).card + (keep A (fun t => nom t ∧ ¬ affected t)).card =
          (keep A nom).card := by
  classical
  let u := keep A affected
  let v := keep A (fun t => nom t ∧ ¬ affected t)
  have hdis : Disjoint u v := by
    rw [Finset.disjoint_left]
    intro k hk hv
    exact ((mem_keep A (fun t => nom t ∧ ¬ affected t) k).mp hv).2.2
      (((mem_keep A affected k).mp hk).2)
  have hun : u ∪ v = keep A nom := by
    ext k
    change k ∈ keep A affected ∪ keep A (fun t => nom t ∧ ¬ affected t) ↔ _
    simp only [keep, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hk,ha⟩|⟨hk,hn,_⟩)
      · exact ⟨hk,h k ha⟩
      · exact ⟨hk,hn⟩
    · rintro ⟨hk,hn⟩
      by_cases ha : affected k
      · exact Or.inl ⟨hk,ha⟩
      · exact Or.inr ⟨hk,hn,ha⟩
  rw [← hun,Finset.card_union_of_disjoint hdis]

theorem window_loss (A : Finset T) (nom affected : T → Prop) (q : ℕ)
    (h : ∀ t, affected t → nom t) (hq : q ≤ (keep A nom).card) :
    (keep A affected).card < q ↔
      (keep A nom).card - q < (keep A (fun t => nom t ∧ ¬ affected t)).card := by
  have e := loss_partition A nom affected h
  omega

theorem egress_window_exact (A : Finset T) (walk : T → Prop)
    (good later : T → S → Prop) (q : ℕ)
    (h : ∀ t s, later t s → good t s)
    (h0 : q ≤ (keep A (fun t => walk t ∨ ∃ s, good t s)).card) :
    (keep A (fun t => walk t ∨ ∃ s, later t s)).card < q ↔
      (keep A (fun t => walk t ∨ ∃ s, good t s)).card - q <
      (keep A (fun t => (∃ s, good t s) ∧ ¬ walk t ∧
        ∀ s, good t s → ¬ later t s)).card := by
  have hm (t : T) : (walk t ∨ ∃ s, later t s) → (walk t ∨ ∃ s, good t s) := by
    rintro (hw | ⟨s,hs⟩)
    · exact Or.inl hw
    · exact Or.inr ⟨s,h t s hs⟩
  have f := window_loss A _ _ q hm h0
  have eq : (fun t => (walk t ∨ ∃ s, good t s) ∧ ¬ (walk t ∨ ∃ s, later t s)) =
    fun t => (∃ s, good t s) ∧ ¬ walk t ∧ ∀ s, good t s → ¬ later t s := by
    funext t
    exact propext (egress_loss _ _ _ (good t) (later t) Iff.rfl Iff.rfl (h t))
  rwa [eq] at f


def mass (A : Finset B) (w : B → ℤ) (p : B → Prop) [DecidablePred p] : ℤ :=
  ∑ i ∈ A, if p i then w i else 0

theorem weighted_window_loss (A : Finset B) (w : B → ℤ)
    (good surviving : B → Prop) [DecidablePred good] [DecidablePred surviving]
    (h : ∀ b, surviving b → good b) :
      mass A w good - mass A w surviving = mass A w (fun b => good b ∧ ¬ surviving b) := by
  unfold mass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases s : surviving i
  · simp [s,h i s]
  · by_cases g : good i <;> simp [s,g]

#print axioms egress_loss
#print axioms anchored_losses
#print axioms window_loss
#print axioms weighted_window_loss
#print axioms egress_window_exact
end JobAccess
