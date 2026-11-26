import ZeroRedundancy
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.EquivFin

open Finset
namespace Unshardable
variable {A V : Type*} [DecidableEq A] [DecidableEq V]

def markerCode (z o mark : A) (next : V → V) (x : V→A) (i : V) : A :=
  if x (next i)=mark then Equiv.swap z o (x i) else x i

lemma marker_test (z o mark : A) (hz : mark≠z) (ho : mark≠o)
    (next : V→V) (x : V→A) (i : V) :
    markerCode z o mark next x i=mark ↔ x i=mark := by
  have h := Equiv.swap_apply_of_ne_of_ne hz ho
  by_cases H : x (next i)=mark
  · rw [markerCode,if_pos H]
    calc
      _ ↔ (Equiv.swap z o) (x i) = (Equiv.swap z o) mark := by rw [h]
      _ ↔ _ := (Equiv.swap z o).injective.eq_iff
  · simp [markerCode,H]

lemma marker_involutive (z o mark : A) (hz : mark≠z) (ho : mark≠o) (next : V→V) :
    Function.Involutive (markerCode z o mark next) := by
  intro x
  funext i
  by_cases h : x (next i)=mark
  · have ht := (marker_test z o mark hz ho next x (next i)).mpr h
    rw [markerCode,if_pos ht,markerCode,if_pos h]
    exact Equiv.swap_apply_self _ _ _
  · have ht := fun t => h ((marker_test z o mark hz ho next x (next i)).mp t)
    rw [markerCode,if_neg ht,markerCode,if_neg h]

lemma marker_det_iff (z o mark : A) (hzo : z≠o) (hz : mark≠z) (ho : mark≠o)
    (next : V→V) (i : V) (hn : next i≠i) (S : Finset V) :
    Determines (markerCode z o mark next) S i ↔ i∈S ∧ next i∈S := by
  let C := markerCode z o mark next
  have hv : Function.Involutive C := marker_involutive z o mark hz ho next
  change Determines C S i ↔ _
  constructor
  · intro h
    have observation (x y : V→A) (e : ∀ j∈S,x j=y j) : C x i=C y i :=
      h (C x) (C y) (fun j hj => by rw [hv x,hv y]; exact e j hj)
    refine ⟨?_,?_⟩
    · by_cases hi : i∈S
      · exact hi
      exfalso
      let x : V→A := fun _ => z
      let y := Function.update x i o
      have he := observation x y (fun j hj => by
        have hh : j≠i := fun h => hi (h ▸ hj)
        simp [y,Function.update_of_ne hh])
      simp [C,markerCode,x,y,Function.update_of_ne hn,Ne.symm hz,hzo] at he
    · by_cases hi : next i∈S
      · exact hi
      exfalso
      let x : V→A := fun _ => z
      let y := Function.update x (next i) mark
      have he := observation x y (fun j hj => by
        have hh : j≠next i := fun h => hi (h ▸ hj)
        simp [y,Function.update_of_ne hh])
      simp [C,markerCode,x,y,Function.update_of_ne (Ne.symm hn),Ne.symm hz,hzo] at he
  · intro ⟨hi,hj⟩ x y he
    have hC : C (C x) i=C (C y) i := by
      change (if C x (next i)=mark then Equiv.swap z o (C x i) else C x i) =
        (if C y (next i)=mark then Equiv.swap z o (C y i) else C y i)
      rw [he _ hi,he _ hj]
    simpa only [hv x,hv y] using hC

variable [Fintype A]

lemma cycle_succ_ne (k : ℕ) (hk : 2≤k) (i : Fin k) : finRotate k i≠i := by
  have h := support_finRotate_of_le hk
  exact Equiv.Perm.mem_support.mp (by rw [h]; exact Finset.mem_univ _)

lemma cycle_exit (k : ℕ) (hk : 2≤k) (S : Finset (Fin k)) (hne : S.Nonempty)
    (hp : S.card<k) : ∃ i∈S, finRotate k i∉S := by
  obtain ⟨a,ha⟩ := hne
  have H : S.card < (Finset.univ : Finset (Fin k)).card := by simpa using hp
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_not_mem_of_card_lt_card H
  by_contra! h
  obtain ⟨j,hj⟩ := (isCycle_finRotate_of_le hk).exists_pow_eq (cycle_succ_ne k hk a)
    (cycle_succ_ne k hk b)
  have hall (u : ℕ) : (finRotate k ^ u) a ∈ S := by
    induction u with
    | zero => simpa using ha
    | succ u ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact h _ ih
  exact hb (hj ▸ hall j)

/-- For every alphabet of at least three symbols, a unit-rate involution
attains the optimum survival curve for every proper nonempty survivor set. -/
theorem unit_marker_optimum (k : ℕ) (hk : 2≤k) (hA : 3≤Fintype.card A) :
    ∃ C : (Fin k→A) → Fin k→A, Function.Involutive C ∧ LocalityTwo C ∧
      (∀ S : Finset (Fin k), S.Nonempty → S.card<k →
        (determined C S).card+1≤S.card) ∧
      ∀ t : ℕ, 0<t → t<k → ∃ S : Finset (Fin k), S.card=t ∧ (determined C S).card+1=t := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 3) (β:=A) (by simpa using hA)
  let z := e 0
  let o := e 1
  let m := e 2
  have hzo : z≠o := fun h => (by decide : (0:Fin 3)≠1) (e.injective h)
  have hz : m≠z := fun h => (by decide : (2:Fin 3)≠0) (e.injective h)
  have ho : m≠o := fun h => (by decide : (2:Fin 3)≠1) (e.injective h)
  let C := markerCode z o m (finRotate k)
  have hloc : LocalityTwo C := by
    intro i
    refine ⟨{i,finRotate k i},by simp [Finset.card_pair,Ne.symm (cycle_succ_ne k hk i)],?_⟩
    exact (marker_det_iff z o m hzo hz ho _ i (cycle_succ_ne k hk i) _).mpr (by simp)
  have hcard (S : Finset (Fin k)) (hn : S.Nonempty) (hs : S.card<k) :
      (determined C S).card+1≤S.card := by
    obtain ⟨i,hi,hj⟩ := cycle_exit k hk S hn hs
    have hsub : determined C S ⊆ S.erase i := by
      intro j h
      have H := (marker_det_iff z o m hzo hz ho _ j (cycle_succ_ne k hk j) S).mp
        ((mem_determined C S j).mp h)
      exact Finset.mem_erase.mpr ⟨fun a=> hj (a ▸ H.2),H.1⟩
    have H := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hi] at H
    have h := Finset.card_pos.mpr hn
    omega
  refine ⟨C,marker_involutive z o m hz ho _,hloc,hcard,?_⟩
  intro t ht htk
  have hA' : 1<Fintype.card A := by omega
  obtain ⟨S,hS,h⟩ := unit_survival_converse C hA' hloc t (by simpa using htk.le)
  have H := hcard S (Finset.card_pos.mp (by omega)) (by omega)
  exact ⟨S,hS,by omega⟩

#print axioms unit_marker_optimum
end Unshardable
