import LowDegree
import CurvePolynomial

open Finset
open scoped BigOperators
namespace Unshardable
set_option linter.unusedSectionVars false

variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V] [DecidableEq M] [DecidableEq V]

def Locality (C : (M → A) → V → A) (l : ℕ) : Prop :=
  ∀ i, ∃ S : Finset V, S.card ≤ l ∧ Determines C S i

def affected (S : M → Finset V) (E : Finset V) : Finset M :=
  E.biUnion (incidence S)

theorem mem_affected (S : M → Finset V) (E : Finset V) (i : M) :
    i ∈ affected S E ↔ ∃ j ∈ E, j ∈ S i := by
  simp [affected, incidence]

theorem affected_card_le (S : M → Finset V) (E : Finset V) :
    (affected S E).card ≤ ∑ v∈E, degrees S v :=
  Finset.card_biUnion_le

theorem degree_budget (S : M → Finset V) (l : ℕ) (hS : ∀ i, (S i).card ≤ l) :
    ∑ j, degrees S j ≤ l * Fintype.card M := by
  rw [degree_sum]
  calc
    _ ≤ ∑ _i : M, l := Finset.sum_le_sum (fun i _ => hS i)
    _ = _ := by simp [Nat.mul_comm]

theorem high_degree_rest (S : M → Finset V) (l r d : ℕ)
    (hS : ∀ i, (S i).card ≤ l) (hn : Fintype.card V = Fintype.card M + r)
    (hl : 0 < l) (hd : d ≤ Fintype.card V)
    (hLow : ((Finset.univ : Finset V).filter (fun v => degrees S v ≤ l-1)).card ≤ d) :
    ∃ E : Finset V, E.card = d ∧
      (∑ v∈E, degrees S v) + l*r ≤ l*d := by
  classical
  let L := (Finset.univ : Finset V).filter (fun v => degrees S v ≤ l-1)
  obtain ⟨E,hLE,_,hEd⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ L) hLow (by simpa using hd)
  let H := (Finset.univ : Finset V) \ E
  have hHC : H.card = Fintype.card V-d := by
    simp [H, Finset.card_sdiff (Finset.subset_univ E), hEd]
  have hH (v : V) (hv : v ∈ H) : l ≤ degrees S v := by
    have hvL : v ∉ L := fun hyp => (Finset.mem_sdiff.mp hv).2 (hLE hyp)
    have hy : ¬ degrees S v ≤ l-1 := fun h => hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    omega
  have hHmass : l*(Fintype.card V-d) ≤ ∑ v∈H, degrees S v := by
    rw [← hHC]
    simpa [Nat.mul_comm] using
      (Finset.sum_le_sum (s := H) (f := fun _ => l) (g := degrees S) hH)
  have hsplit : (∑ v∈H, degrees S v) + (∑ v∈E, degrees S v) = ∑ v, degrees S v :=
    Finset.sum_sdiff (Finset.subset_univ E)
  have hBudget := degree_budget S l hS
  have h₁ : l*(Fintype.card V-d)+l*d = l*Fintype.card V := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hd]
  have h₂ : l*Fintype.card V = l*Fintype.card M+l*r := by rw [hn,Nat.mul_add]
  exact ⟨E,hEd,by omega⟩

theorem near_full_low_degrees (S : M → Finset V) (l r d : ℕ)
    (hS : ∀ i, (S i).card ≤ l) (hn : Fintype.card V = Fintype.card M + r)
    (hl : 0 < l) (hd : d ≤ Fintype.card V) (hdr : d ≤ l*r) :
    ∃ E : Finset V, E.card = d ∧ (affected S E).card ≤ (l-1)*d := by
  classical
  let L := (Finset.univ : Finset V).filter (fun v => degrees S v ≤ l-1)
  by_cases hh : d ≤ L.card
  · obtain ⟨E,hEL,hEd⟩ := Finset.exists_subset_card_eq hh
    refine ⟨E,hEd,(affected_card_le S E).trans ?_⟩
    calc
      _ ≤ ∑ _v∈E, (l-1) := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp (hEL hv)).2)
      _ = _ := by simp [hEd,Nat.mul_comm]
  · obtain ⟨E,hE,hm⟩ := high_degree_rest S l r d hS hn hl hd
      (show L.card ≤ d by omega)
    have h₃ : (l-1)*d+d = l*d := by
      calc
        _ = (l-1)*d + 1*d := by simp
        _ = ((l-1)+1)*d := by rw [Nat.add_mul]
        _ = _ := by rw [Nat.sub_add_cancel (show 1≤l by omega)]
    exact ⟨E,hE,(affected_card_le S E).trans (by omega)⟩

theorem not_determined_sub_affected (C : (M → A) → V → A) (S : M → Finset V)
    (hS : ∀ i, Determines C (S i) i) (E : Finset V) :
    (Finset.univ : Finset M) \ determined C (Finset.univ \ E) ⊆ affected S E := by
  intro i hi
  by_contra hn
  have hsub : S i ⊆ (Finset.univ : Finset V) \ E := by
    intro j hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hn ((mem_affected S E i).mpr ⟨j,h,hj⟩)⟩
  exact (Finset.mem_sdiff.mp hi).2 ((mem_determined C _ i).mpr (determines_mono C hsub i (hS i)))

theorem near_full_converse (C : (M → A) → V → A) (l r d : ℕ)
    (hLocal : Locality C l) (hn : Fintype.card V = Fintype.card M+r)
    (hl : 0 < l) (hd : d ≤ Fintype.card V) (hdr : d ≤ l*r) :
    ∃ T : Finset V, T.card = Fintype.card V-d ∧
      Fintype.card M - (determined C T).card ≤ (l-1)*d := by
  classical
  choose S hs hS using hLocal
  obtain ⟨E,hE,hbound⟩ := near_full_low_degrees S l r d hs hn hl hd hdr
  refine ⟨Finset.univ \ E, by simp [Finset.card_sdiff (Finset.subset_univ E), hE], ?_⟩
  have h := Finset.card_le_card (not_determined_sub_affected C S hS E)
  rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ] at h
  exact h.trans hbound

theorem near_full_gap (C : (M → A) → V → A) (l r s : ℕ) (hk : 0 < Fintype.card M)
    (hLocal : Locality C l) (hn : Fintype.card V = Fintype.card M+r)
    (hl : 2 ≤ l) (hr : 1 ≤ r) (hA : 1 < Fintype.card A) (hGap : GapAt C s) :
    s ≤ min (Fintype.card M) ((l-1)*(r+1)) := by
  have hrd : r+1 ≤ l*r := by
    have hd := Nat.mul_le_mul_right r hl
    omega
  obtain ⟨T,hT,hd⟩ := near_full_converse C l r (r+1) hLocal hn (by omega)
    (by omega) hrd
  have hcap := determined_card_le C T hA
  have H := hGap T (by omega)
  exact le_min (by omega) (H.trans hd)

#print axioms near_full_converse
#print axioms near_full_gap
end Unshardable

namespace Unshardable
open scoped BigOperators
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V] [DecidableEq M] [DecidableEq V]

theorem overlap_cost (S : M → Finset V) (E : Finset V) {u v : V}
    (hu : u ∈ E) (hv : v ∈ E) (hUV : u ≠ v) {i : M}
    (hui : i ∈ incidence S u) (hvi : i ∈ incidence S v) :
    (affected S E).card < ∑ w∈E, degrees S w := by
  classical
  have hmem : i ∈ incidence S u ∩ affected S (E.erase u) := by
    refine Finset.mem_inter.mpr ⟨hui,?_⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨v,Finset.mem_erase.mpr ⟨Ne.symm hUV,hv⟩,hvi⟩
  have hpos := Finset.card_pos.mpr (show (incidence S u ∩ affected S (E.erase u)).Nonempty from ⟨i,hmem⟩)
  have hAff : affected S E = incidence S u ∪ affected S (E.erase u) := by
    conv_lhs => rw [← Finset.insert_erase hu]
    exact Finset.biUnion_insert
  have hc := Finset.card_union_add_card_inter (incidence S u) (affected S (E.erase u))
  have htop := affected_card_le S (E.erase u)
  have hsplit := Finset.sum_erase_add E (degrees S) hu
  change (incidence S u ∪ affected S (E.erase u)).card +
    (incidence S u ∩ affected S (E.erase u)).card =
    degrees S u + (affected S (E.erase u)).card at hc
  rw [hAff]
  omega

theorem low_structure (S : M → Finset V) (l r : ℕ)
    (hS : ∀ i, (S i).card ≤ l) (hn : Fintype.card V = Fintype.card M+r)
    (hl : 3 ≤ l) (hr : 1 ≤ r) (hk : 0 < Fintype.card M)
    (hHit : ∀ E : Finset V, E.card = r+1 → (l-1)*(r+1) ≤ (affected S E).card) :
    let L := (Finset.univ : Finset V).filter (fun v => degrees S v ≤ l-1)
    r+1 ≤ L.card ∧ l*r ≤ L.card ∧
      (∀ v ∈ L, degrees S v = l-1) ∧ (L : Set V).PairwiseDisjoint (incidence S) := by
  classical
  let d := r+1
  change ∀ E : Finset V, E.card = d → (l-1)*d ≤ (affected S E).card at hHit
  let L := (Finset.univ : Finset V).filter (fun v => degrees S v ≤ l-1)
  have hgt : l < (l-1)*d := by
    have hc := Nat.mul_le_mul_left (l-1) (show 2 ≤ d by omega)
    have hd : (l-1)*2 = 2*(l-1) := Nat.mul_comm _ _
    omega
  have ht : l*d=l*r+l := by simp [d,Nat.mul_add]
  have hLow : d ≤ L.card := by
    by_contra! h
    obtain ⟨E,hE,hMass⟩ := high_degree_rest S l r d hS hn (by omega) (by omega)
      (show L.card ≤ d by omega)
    have h₁ := affected_card_le S E
    have h₂ := hHit E hE
    omega
  have hdeg (v : V) (hv : v ∈ L) : degrees S v = l-1 := by
    have hin := (Finset.mem_filter.mp hv).2
    by_cases he : degrees S v = l-1
    · exact he
    exfalso
    have h := lt_of_le_of_ne hin he
    obtain ⟨E,hvE,hEL,hE⟩ := Finset.exists_subsuperset_card_eq
      (Finset.singleton_subset_iff.mpr hv) (show ({v} : Finset V).card ≤ d by simp [d]) hLow
    have hev := hvE (show v ∈ ({v} : Finset V) by simp)
    have hs : ∑ w∈E.erase v, degrees S w ≤ (l-1)*(d-1) := by
      have H := Finset.sum_le_sum (s := E.erase v)
        (f := degrees S) (g := fun _ => l-1)
        (fun j hj => (Finset.mem_filter.mp (hEL (Finset.mem_of_mem_erase hj))).2)
      simpa [Finset.card_erase_of_mem hev,hE,Nat.mul_comm] using H
    have hsplit := Finset.sum_erase_add E (degrees S) hev
    have h₁ := affected_card_le S E
    have h₂ := hHit E hE
    have h₃ : (l-1)*(d-1)+(l-1)=(l-1)*d := by
      calc
        _ = (l-1)*(d-1)+(l-1)*1 := by simp
        _ = (l-1)*((d-1)+1) := by rw [Nat.mul_add]
        _ = _ := by rw [Nat.sub_add_cancel (show 1≤d by omega)]
    omega
  have hsumL : ∑ v∈L, degrees S v = (l-1)*L.card := by
    rw [Finset.sum_congr rfl hdeg]
    simp [Nat.mul_comm]
  have hcardL : l*r ≤ L.card := by
    let H := (Finset.univ : Finset V) \ L
    have hHC : H.card = Fintype.card V-L.card := by
      simp [H,Finset.card_sdiff (Finset.subset_univ L)]
    have hH : l*(Fintype.card V-L.card) ≤ ∑ v∈H, degrees S v := by
      rw [← hHC]
      have hh := Finset.sum_le_sum (s := H) (f := fun _ => l) (g := degrees S) (by
        intro v hv
        change l ≤ degrees S v
        have hnL := (Finset.mem_sdiff.mp hv).2
        have hh : ¬ degrees S v ≤ l-1 :=
          fun h => hnL (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        omega)
      simpa [Nat.mul_comm] using hh
    have hsplit : (∑ v∈H, degrees S v)+(∑ v∈L, degrees S v)=∑ v, degrees S v :=
      Finset.sum_sdiff (Finset.subset_univ L)
    have hbudget := degree_budget S l hS
    have h₁ : l*(Fintype.card V-L.card)+l*L.card = l*Fintype.card V := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (Finset.card_le_univ L)]
    have h₂ : l*Fintype.card V=l*Fintype.card M+l*r := by rw [hn,Nat.mul_add]
    have h₃ : (l-1)*L.card+L.card=l*L.card := by
      calc
        _ = (l-1)*L.card + 1*L.card := by simp
        _ = ((l-1)+1)*L.card := by rw [Nat.add_mul]
        _ = _ := by rw [Nat.sub_add_cancel (show 1≤l by omega)]
    omega
  have hdis : (L : Set V).PairwiseDisjoint (incidence S) := by
    intro u hu v hv hne
    change Disjoint (incidence S u) (incidence S v)
    by_cases h : Disjoint (incidence S u) (incidence S v)
    · exact h
    exfalso
    obtain ⟨i,hi⟩ := Finset.not_disjoint_iff.mp h
    obtain ⟨E,hup,hEL,hE⟩ := Finset.exists_subsuperset_card_eq
      (show ({u,v}:Finset V) ⊆ L from by change u ∈ L at hu; change v ∈ L at hv; simp [hu,hv,Finset.insert_subset_iff])
      (show ({u,v}:Finset V).card ≤ d by simp [Finset.card_pair,hne,d]; omega) hLow
    have huv : u ∈ E := hup (by simp)
    have hvv : v ∈ E := hup (by simp)
    have hlt := overlap_cost S E huv hvv hne hi.1 hi.2
    have heq : ∑ w∈E, degrees S w = (l-1)*d := by
      rw [Finset.sum_congr rfl (fun j hj => hdeg j (hEL hj))]
      simp [hE,Nat.mul_comm]
    exact (not_lt_of_ge (hHit E hE)) (heq ▸ hlt)
  exact ⟨hLow,hcardL,hdeg,hdis⟩

theorem minimum_length_coverage (S : M → Finset V) (l r : ℕ)
    (hS : ∀ i, (S i).card ≤ l) (hn : Fintype.card V = Fintype.card M+r)
    (hl : 3 ≤ l) (hr : 1 ≤ r) (hk : 0 < Fintype.card M)
    (hHit : ∀ E : Finset V, E.card = r+1 → (l-1)*(r+1) ≤ (affected S E).card) :
    r*(l*(l-1)+1) ≤ Fintype.card V := by
  classical
  let L := (Finset.univ : Finset V).filter (fun v => degrees S v ≤ l-1)
  obtain ⟨_,hcardL,hdeg,hdis⟩ := low_structure S l r hS hn hl hr hk hHit
  have hsumL : ∑ v∈L, degrees S v = (l-1)*L.card := by
    rw [Finset.sum_congr rfl hdeg]
    simp [Nat.mul_comm,L]
  have hm : (l-1)*L.card ≤ Fintype.card M := by
    have htot := Finset.card_le_univ (affected S L)
    rw [affected, Finset.card_biUnion hdis] at htot
    rw [← hsumL]
    exact htot
  have hfin := (Nat.mul_le_mul_left (l-1) hcardL).trans hm
  rw [Nat.mul_add,mul_one,show r*(l*(l-1))=(l-1)*(l*r) by ac_rfl]
  omega

#print axioms minimum_length_coverage
end Unshardable

namespace Unshardable
open PrescribedRS
open scoped BigOperators
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V] [DecidableEq M] [DecidableEq V]

theorem optimum_requires_length (C : (M → A) → V → A) (l r : ℕ)
    (hA : 1 < Fintype.card A) (hLocal : Locality C l)
    (hn : Fintype.card V = Fintype.card M+r)
    (hl : 3 ≤ l) (hr : 1 ≤ r) (hk : 0 < Fintype.card M)
    (hGap : GapAt C ((l-1)*(r+1))) : r*(l*(l-1)+1) ≤ Fintype.card V := by
  classical
  choose S hs hS using hLocal
  apply minimum_length_coverage S l r hs hn hl hr hk
  intro E hE
  let T := (Finset.univ : Finset V) \ E
  have hT : T.card = Fintype.card M-1 := by
    simp [T, Finset.card_sdiff (Finset.subset_univ E), hE,hn]
    omega
  have hcap := determined_card_le C T hA
  have hg := hGap T (by omega)
  have hl := Finset.card_le_card (not_determined_sub_affected C S hS E)
  rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ] at hl
  exact hg.trans hl

theorem affected_mono (S : M → Finset V) {E E' : Finset V} (h : E ⊆ E') :
    affected S E ⊆ affected S E' := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := (mem_affected S E i).mp hi
  exact (mem_affected S E' i).mpr ⟨j,h hj,hij⟩

theorem exact_affected_count (C : (M → A) → V → A) (S : M → Finset V)
    (E : Finset V)
    (h : ∀ i, Determines C (Finset.univ \ E) i ↔ S i ⊆ Finset.univ \ E) :
    Fintype.card M - (determined C (Finset.univ \ E)).card = (affected S E).card := by
  classical
  have he : affected S E = Finset.univ \ determined C (Finset.univ \ E) := by
    ext i
    rw [mem_affected, Finset.mem_sdiff, mem_determined, h]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j,hj,hi⟩ hs
      exact (Finset.mem_sdiff.mp (hs hi)).2 hj
    · intro hsub
      obtain ⟨j,hj,hn⟩ := Finset.not_subset.mp hsub
      exact ⟨j,by simpa using hn,hj⟩
  rw [he, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]

theorem gap_from_layout (C : (M → A) → V → A) (S : M → Finset V) (r s : ℕ)
    (hn : Fintype.card V = Fintype.card M + r)
    (hSmall : ∀ (T : Finset V) (_ : T.card < Fintype.card M) (i : M),
      Determines C T i ↔ S i ⊆ T)
    (hM : ∀ (T : Finset V) (_ : Fintype.card M ≤ T.card) (a b : M→A),
      (∀ j ∈ T, C a j = C b j) → a = b)
    (hcov : ∀ E : Finset V, E.card=r+1 → s≤(affected S E).card) :
    GapAt C s := by
  classical
  intro T hT
  have hSmallT : T.card < Fintype.card M := by
    by_contra! hs
    have hh : determined C T = Finset.univ := by
      ext i
      simp only [mem_determined,Finset.mem_univ,iff_true]
      intro x y hxy
      exact congrFun (hM T hs x y hxy) i
    rw [hh, Finset.card_univ] at hT
    exact (lt_irrefl _) hT
  let E := (Finset.univ : Finset V) \ T
  have hE : E.card=Fintype.card V-T.card := by
    simp [E,Finset.card_sdiff (Finset.subset_univ T)]
  have hEC : (Finset.univ : Finset V) \ E = T := by
    ext i; simp [E]
  obtain ⟨B,hB,hBC⟩ := Finset.exists_subset_card_eq (s := E) (show r+1≤E.card by omega)
  have H := (hcov B hBC).trans (Finset.card_le_card (affected_mono S hB))
  rw [← exact_affected_count C S E (fun i => hSmall _ (hEC.symm ▸ hSmallT) i),hEC] at H
  exact H

#print axioms optimum_requires_length
#print axioms gap_from_layout
end Unshardable
