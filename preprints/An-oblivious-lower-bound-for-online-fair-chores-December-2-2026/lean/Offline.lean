import Gadget
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

open scoped BigOperators
namespace ObliviousChores

theorem share_nonneg {s : ℕ} (d : Draw s) (i : Agent s) : 0≤share d i := by
  classical
  unfold share
  split <;> positivity

theorem offline_exact {s : ℕ} (hs : 2≤s) (d : Draw s) :
    ∃ (p : Draw s) (a : Agent s), a ∈ eligible d ∧ Pass 1 d p a := by
  classical
  have h : s ≤ (eligible d)ᶜ.card := by
    rw [Finset.card_compl,eligible_card,Fintype.card_fin]
    have hb : 2*s ≤ s*s := Nat.mul_le_mul_right s hs
    omega
  have h' : Fintype.card (Fin s) ≤ Fintype.card ↥((eligible d)ᶜ : Finset (Agent s)) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact h
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le h'
  let p : Draw s := fun j => (E j).val
  have inj : Function.Injective p := fun _ _ e => E.injective (Subtype.ext e)
  have out (j : Fin s) : p j∉eligible d := Finset.mem_compl.mp (E j).property
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(eligible d).card by rw [eligible_card]; omega)
  refine ⟨p,a,ha,?_⟩
  intro i
  have h₀ : prefixLoad p i≤1 := by
    unfold prefixLoad
    rw [Finset.card_le_one]
    intro x hx y hy
    exact inj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hn : i=a → prefixLoad p i=0 := by
    rintro rfl
    unfold prefixLoad
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    exact out x ((Finset.mem_filter.mp hx).2.symm ▸ ha)
  have hb : load p a i≤1 := by
    unfold load
    by_cases e : a=i
    · rw [if_pos e,hn e.symm]
    · simp [e,h₀]
  have hr : (load p a i:ℝ) ≤ 1 := by exact_mod_cast hb
  rw [one_mul]
  exact (sub_nonpos.mpr hr).trans (share_nonneg d i)

end ObliviousChores
#print axioms ObliviousChores.offline_exact
