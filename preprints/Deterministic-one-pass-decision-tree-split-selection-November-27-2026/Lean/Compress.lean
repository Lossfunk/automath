import Size
namespace MergeableSplit
open Finset
open scoped BigOperators

variable {h : ℕ}
def direct (u v : Node h) : Prop := v≠root h ∧ parent v=u
instance (u v : Node h) : Decidable (direct u v) := by unfold direct; infer_instance

theorem direct_depth {u v : Node h} (hv : direct u v) : depth v=depth u+1 := by
  have hn : depth v≠0 := fun h=>hv.1 (root_unique h)
  have hd := congrArg depth hv.2
  simp only [parent_depth] at hd
  omega

theorem direct_ne {u v : Node h} (hv : direct u v) : v≠u := by
  intro hh
  have hd := direct_depth hv
  rw [hh] at hd
  omega

theorem direct_contains {u v : Node h} (hv : direct u v) : lo u≤lo v ∧ hi v≤hi u := by
  have hn : 0<depth v := by
    by_contra h'
    exact hv.1 (root_unique (by omega))
  obtain ⟨hp,b,he⟩ := child_bit v hn
  have hh := child_contained (parent v) hp b
  rwa [he,hv.2] at hh

def eligible (K : ℕ) (c : Node h→ℕ) (u : Node h) : Prop :=
  0<directChildMass c u ∧ K*(c u+directChildMass c u)≤∑ v,c v
instance (K : ℕ) (c : Node h→ℕ) (u : Node h) : Decidable (eligible K c u) := by
  unfold eligible
  infer_instance

def relocate (u v : Node h) : Node h := if direct u v then u else v
def afterMove (u : Node h) (c : Node h→ℕ) (v : Node h) : ℕ :=
  if v=u then c u+directChildMass c u else if direct u v then 0 else c v

def cap (K : ℕ) (c : Node h→ℕ) : Prop := ∀ v, depth v<h → K*c v≤∑ i,c i

theorem direct_irrefl (u : Node h) : ¬ direct u u := fun hu=>direct_ne hu rfl

theorem move_counter {R : Type*} [Fintype R] (w : R→ℕ) (a : R→Node h) (u : Node h) :
    counter w (fun i=>relocate u (a i)) = afterMove u (counter w a) := by
  classical
  funext v
  by_cases he : v=u
  · subst v
    rw [afterMove,if_pos rfl]
    change (∑ i,if relocate u (a i)=u then w i else 0) =
      counter w a u + directChildMass (counter w a) u
    have hd : directChildMass (counter w a) u = ∑ i, if direct u (a i) then w i else 0 :=
      bucket_sum w a (direct u)
    rw [hd,counter,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h1 : a i=u
    · simp [h1,relocate,direct_irrefl]
    · by_cases h2 : direct u (a i)
      · simp [h1,h2,relocate]
      · simp [h1,h2,relocate]
  · rw [afterMove,if_neg he]
    by_cases hd : direct u v
    · rw [if_pos hd,counter]
      apply Finset.sum_eq_zero
      intro i _
      have hn : relocate u (a i)≠v := by
        unfold relocate
        split
        · exact Ne.symm he
        · next hh => intro hh'; exact hh (hh' ▸ hd)
      simp [hn]
    · rw [if_neg hd,counter,counter]
      apply Finset.sum_congr rfl
      intro i _
      have hh : relocate u (a i)=v ↔ a i=v := by
        unfold relocate
        split
        · next e =>
          constructor
          · intro h'; exact (he h'.symm).elim
          · intro h'; exact (hd (h' ▸ e)).elim
        · simp
      simp [hh]

theorem move_preserve {R : Type*} [Fintype R] (x : R→Fin (2^h)) (w : R→ℕ)
    (a : R→Node h) (u : Node h) (K : ℕ) (hv : valid x a) (hc : cap K (counter w a))
    (hm : eligible K (counter w a) u) :
    valid x (fun i=>relocate u (a i)) ∧ cap K (afterMove u (counter w a)) := by
  refine ⟨?_,?_⟩
  · intro i
    by_cases hh : direct u (a i)
    · have hcon := direct_contains hh
      simpa only [relocate,if_pos hh] using
        (show lo u≤(x i).val ∧ (x i).val<hi u from
          ⟨hcon.1.trans (hv i).1,(hv i).2.trans_le hcon.2⟩)
    · simpa only [relocate,if_neg hh] using hv i
  have ht : (∑ v,afterMove u (counter w a) v)=∑ v,counter w a v := by
    rw [← move_counter,total_counter,total_counter]
  intro v hd
  rw [ht,afterMove]
  by_cases he : v=u
  · subst v
    simp only [if_pos rfl]
    exact hm.2
  · rw [if_neg he]
    split
    · simp
    · exact hc v hd

def potential (c : Node h→ℕ) : ℕ := ∑ v, if 0<c v then depth v else 0

theorem positive_direct {c : Node h→ℕ} {u : Node h}
    (hp : 0<directChildMass c u) : ∃ v, direct u v ∧ 0<c v := by
  classical
  by_contra! hn
  have h0 : directChildMass c u=0 := by
    unfold directChildMass
    apply Finset.sum_eq_zero
    intro v _
    by_cases hw : direct u v
    · have hh : c v=0 := by have := hn v hw; omega
      simp [hh]
    · change (if direct u v then c v else 0)=0
      simp [hw]
  omega

theorem potential_decreases {K : ℕ} {c : Node h→ℕ} {u : Node h} (he : eligible K c u) :
    potential (afterMove u c)<potential c := by
  classical
  obtain ⟨v,hv,hvp⟩ := positive_direct he.1
  have hne := direct_ne hv
  have hh (p : Node h) :
      (if 0<afterMove u c p then depth p else 0) + (if p=v then depth v else 0)
      ≤ (if 0<c p then depth p else 0) + (if p=u then depth u else 0) := by
    by_cases huv : p=u
    · subst p
      have hn : u≠v := Ne.symm hne
      simp only [hn,if_false,if_pos rfl,if_true,Nat.add_zero]
      split <;> omega
    · by_cases hpv : p=v
      · subst p
        simp [afterMove,hne,hv,hvp]
      · simp only [huv,hpv,if_false,Nat.add_zero,afterMove]
        split <;> simp
  have hsum := Finset.sum_le_sum (s:=univ) (fun p _=>hh p)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  have hadd (z : Node h) : (∑ p,if p=z then depth z else 0)=depth z := by simp
  rw [hadd v,hadd u] at hsum
  change potential (afterMove u c)+depth v≤potential c+depth u at hsum
  have hdep := direct_depth hv
  omega

theorem no_eligible_normal {K : ℕ} {c : Node h→ℕ} (hn : ∀ u, ¬eligible K c u) : Normal K c := by
  intro u hu
  have hp := (Finset.mem_filter.mp hu).2
  exact lt_of_not_ge (fun hh=>hn u ⟨hp,hh⟩)

#print axioms move_preserve
#print axioms potential_decreases
end MergeableSplit
