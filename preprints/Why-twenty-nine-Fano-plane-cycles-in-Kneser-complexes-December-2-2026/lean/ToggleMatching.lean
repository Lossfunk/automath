import StagedAcyclic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

namespace KneserIntegral
namespace Toggle

variable {I : Type*} [DecidableEq I]

def partner (i : I) (a : Finset I) : Finset I :=
  if i ∈ a then a.erase i else insert i a

theorem partner_involution (i : I) (a : Finset I) : partner i (partner i a) = a := by
  by_cases h : i ∈ a
  · simp [partner,h, Finset.insert_erase h]
  · simp [partner,h,Finset.erase_insert h]

def alive (F : Finset I → Prop) (pivot : ℕ → I) (a : Finset I) : ℕ → Prop
  | 0 => F a
  | s+1 => alive F pivot a s ∧ ¬ alive F pivot (partner (pivot s) a) s

def removed (F : Finset I → Prop) (pivot : ℕ → I) (s : ℕ) (a : Finset I) : Prop :=
  alive F pivot a s ∧ ¬ alive F pivot a (s+1)

theorem alive_anti (F : Finset I → Prop) (pivot : ℕ → I) (a : Finset I)
    {s t : ℕ} (h : s ≤ t) : alive F pivot a t → alive F pivot a s := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun ht => ih ht.1

theorem removed_iff (F : Finset I → Prop) (pivot : ℕ → I) (s : ℕ) (a : Finset I) :
    removed F pivot s a ↔ alive F pivot a s ∧ alive F pivot (partner (pivot s) a) s := by
  classical
  simp only [removed,alive]
  tauto

theorem removed_unique (F : Finset I → Prop) (pivot : ℕ → I) (a : Finset I)
    {s t : ℕ} (hs : removed F pivot s a) (ht : removed F pivot t a) : s=t := by
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim (hs.2 (alive_anti F pivot a h ht.1))
  · exact h
  · exact False.elim (ht.2 (alive_anti F pivot a h hs.1))

def matched (F : Finset I → Prop) (pivot : ℕ → I) (s : ℕ) (a b : Finset I) : Prop :=
  a = b.erase (pivot s) ∧ pivot s ∈ b ∧ removed F pivot s b

theorem matched_removed_left (F : Finset I → Prop) (pivot : ℕ → I) {s : ℕ}
    {a b : Finset I} (h : matched F pivot s a b) : removed F pivot s a := by
  rcases h with ⟨rfl,hb,hr⟩
  rw [removed_iff] at hr ⊢
  have eq : partner (pivot s) b = b.erase (pivot s) := by simp [partner,hb]
  rw [← eq,partner_involution]
  exact ⟨hr.2,hr.1⟩

theorem matched_card (F : Finset I → Prop) (pivot : ℕ → I) {s : ℕ}
    {a b : Finset I} (h : matched F pivot s a b) : a.card + 1 = b.card := by
  rcases h with ⟨rfl,hb,_⟩
  have hc := Finset.card_erase_of_mem hb
  have hp := Finset.card_pos.mpr ⟨pivot s,hb⟩
  omega

/-- An actual greedy toggle matching cannot have an alternating cycle of facet edges. -/
theorem matching_acyclic (F : Finset I → Prop) (pivot : ℕ → I)
    (k : ℕ) (hk : 0<k) (a b : ℕ→Finset I) (stage : ℕ→ℕ)
    (cycle : a k = a 0)
    (ups : ∀ j<k, matched F pivot (stage j) (a j) (b j))
    (downs : ∀ j<k, ∃ i ∈ b j, a (j+1)=(b j).erase i)
    (notMatchedDown : ∀ j<k, ∀ s, ¬matched F pivot s (a (j+1)) (b j)) : False := by
  classical
  let born (x : Finset I) : ℕ :=
    if h : ∃ s, removed F pivot s x then Classical.choose h else 0
  have born_eq {s : ℕ} {x : Finset I} (h : removed F pivot s x) : born x = s := by
    unfold born
    rw [dif_pos ⟨s,h⟩]
    exact removed_unique F pivot x (Classical.choose_spec (show ∃ t, removed F pivot t x from ⟨s,h⟩)) h
  have lrem (j : ℕ) (hj : j<k) : removed F pivot (stage j) (a j) :=
    matched_removed_left F pivot (ups j hj)
  have rrem (j : ℕ) (hj : j<k) : removed F pivot (stage j) (b j) := (ups j hj).2.2
  have leastExists : ∃ p<k, ∀ j<k, stage p ≤ stage j := by
    let Q (i : ℕ) := ∃ j<k, stage j=i
    have hQ : ∃ i,Q i := ⟨stage 0,0,hk,rfl⟩
    obtain ⟨p,hp,he⟩ := Nat.find_spec hQ
    exact ⟨p,hp,fun j hj => he.symm ▸ Nat.find_min' hQ ⟨j,hj,rfl⟩⟩
  obtain ⟨p,hp,hpmin⟩ := leastExists
  let bit (x : Finset I) (i : I) := decide (i ∈ x)
  refine earliest_stage_no_cycle k a b bit born pivot cycle ?_ p hp ?_ ?_ ?_ ?_ ?_
  · intro j hj i hi
    have hm := (ups j hj).1
    change decide (i ∈ a j) = true at hi
    change decide (i ∈ b j) = true
    rw [decide_eq_true_eq] at hi ⊢
    rw [hm] at hi
    exact Finset.mem_of_mem_erase hi
  · intro j hj
    simp only [born_eq (lrem p hp),born_eq (lrem j hj)]
    exact hpmin j hj
  · intro j hj
    rw [born_eq (lrem j hj),born_eq (rrem j hj)]
  · rw [born_eq (lrem p hp)]
    change decide (pivot (stage p) ∈ a p) = false
    rw [(ups p hp).1]
    simp
  · rw [born_eq (lrem p hp)]
    exact decide_eq_true (ups p hp).2.1
  · intro j hj s hleft hright hb ha
    obtain ⟨i,hi,he⟩ := downs j hj
    have hb' : pivot s ∈ b j := of_decide_eq_true hb
    have ha' : pivot s ∉ a (j+1) := of_decide_eq_false ha
    have hi' : pivot s=i := by
      by_contra! hn
      apply ha'
      rw [he]
      exact Finset.mem_erase.mpr ⟨hn,hb'⟩
    have curB : alive F pivot (b j) s := alive_anti F pivot _ (by rwa [born_eq (rrem j hj)] at hleft) (rrem j hj).1
    have curA : alive F pivot (a (j+1)) s := by
      by_cases hh : j+1=k
      · rw [hh,cycle] at hright ⊢
        exact alive_anti F pivot _ (by rwa [born_eq (lrem 0 hk)] at hright) (lrem 0 hk).1
      · have hnext : j+1<k := by omega
        exact alive_anti F pivot _ (by rwa [born_eq (lrem _ hnext)] at hright) (lrem _ hnext).1
    apply notMatchedDown j hj s
    refine ⟨he.trans (by rw [hi']),hb', (removed_iff F pivot s _).mpr ⟨curB,?_⟩⟩
    rwa [partner,if_pos hb',hi',← he]

end Toggle
end KneserIntegral
#print axioms KneserIntegral.Toggle.matching_acyclic
