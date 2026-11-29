import NearFull
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
namespace Unshardable
set_option linter.unusedSectionVars false
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V] [DecidableEq M] [DecidableEq V]

theorem basic_high_attachment (S : M → Finset V) (l r : ℕ) (hr : 2 ≤ r)
    (L : Finset V) (hL : r ≤ L.card) (hdeg : ∀ v∈L, degrees S v = l-1)
    (hHit : ∀ E : Finset V, E.card = r+1 → (l-1)*(r+1) ≤ (affected S E).card)
    (v : V) (hv : v ∉ L) (hd : degrees S v = l) :
    (incidence S v ∩ affected S L).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_cases hij : i=j
  · exact hij
  exfalso
  obtain ⟨u,hu,hui⟩ := (mem_affected S L i).mp (Finset.mem_inter.mp hi).2
  obtain ⟨w,hw,hwj⟩ := (mem_affected S L j).mp (Finset.mem_inter.mp hj).2
  obtain ⟨P,hP0,hPL,hPr⟩ := Finset.exists_subsuperset_card_eq
    (show ({u,w}:Finset V) ⊆ L by simp [hu,hw,Finset.insert_subset_iff])
    ((Finset.card_insert_le _ _).trans (by simpa using hr)) hL
  let E := insert v P
  have hvP : v∉P := fun h => hv (hPL h)
  have hEr : E.card = r+1 := by simp [E,hvP,hPr]
  have hp : (affected S P).card ≤ (l-1)*r := (affected_card_le S P).trans (by
    rw [Finset.sum_congr rfl (fun j hj => hdeg j (hPL hj))]
    simp [hPr,Nat.mul_comm])
  have hi' : i ∈ incidence S v ∩ affected S P :=
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,
      (mem_affected S P i).mpr ⟨u,hP0 (by simp),hui⟩⟩
  have hj' : j ∈ incidence S v ∩ affected S P :=
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hj).1,
      (mem_affected S P j).mpr ⟨w,hP0 (by simp),hwj⟩⟩
  have hinter := Finset.card_le_card
    (show ({i,j} : Finset M) ⊆ incidence S v ∩ affected S P from
      by simp [hi',hj',Finset.insert_subset_iff])
  rw [Finset.card_pair hij] at hinter
  have he : affected S E = incidence S v ∪ affected S P := Finset.biUnion_insert
  have hb := hHit E hEr
  have htotal := Finset.card_union_add_card_inter (incidence S v) (affected S P)
  change (incidence S v ∪ affected S P).card + _ = degrees S v + _ at htotal
  have hl : 1 ≤ l := by
    have hp' := Finset.mem_inter.mp hi
    have h := Finset.card_pos.mpr (show (incidence S v).Nonempty from ⟨i,hp'.1⟩)
    change 0 < degrees S v at h
    omega
  rw [he] at hb
  rw [Nat.mul_add,Nat.mul_one] at hb
  omega

theorem attachments_double_count (S : M → Finset V) (H : Finset V) (B : Finset M) :
    (∑ v∈H, (incidence S v ∩ B).card) = ∑ i∈B, (S i ∩ H).card := by
  classical
  have h₁ (v) : (incidence S v ∩ B).card = ∑ i∈B, if v ∈ S i then 1 else 0 := by
    have he : incidence S v ∩ B = B.filter (fun i => v ∈ S i) := by
      ext i
      simp [incidence,and_comm]
    rw [he, ← Finset.sum_filter]
    simp
  have h₂ (i) : (S i ∩ H).card = ∑ v∈H, if v ∈ S i then 1 else 0 := by
    have he : S i ∩ H = H.filter (fun v => v ∈ S i) := by
      ext v
      simp [and_comm]
    rw [he, ← Finset.sum_filter]
    simp
  simp_rw [h₁,h₂]
  rw [Finset.sum_comm]

theorem degree_excess_attachment (S : M → Finset V) (l r : ℕ) (hl : 3 ≤ l) (hr : 2 ≤ r)
    (L : Finset V) (hL : r ≤ L.card) (hdeg : ∀ v∈L, degrees S v = l-1)
    (hHit : ∀ E : Finset V, E.card = r+1 → (l-1)*(r+1) ≤ (affected S E).card)
    (v : V) (hv : v ∉ L) (hd : l ≤ degrees S v) :
    (incidence S v ∩ affected S L).card ≤ 1+l*(degrees S v-l) := by
  by_cases h : degrees S v = l
  · have hbase := basic_high_attachment S l r hr L hL hdeg hHit v hv h
    simpa [h] using hbase
  · have hcard := Finset.card_le_card
      (Finset.inter_subset_left : incidence S v ∩ affected S L ⊆ incidence S v)
    change _ ≤ degrees S v at hcard
    let e := degrees S v-l
    have he : 1 ≤ e := by omega
    have hmul : l*e=l*(e-1)+l := by
      calc
        _ = l*((e-1)+1) := by rw [Nat.sub_add_cancel he]
        _ = _ := by simp [Nat.mul_add]
    have hmul2 := Nat.mul_le_mul_right (e-1) (show 1≤l by omega)
    rw [Nat.one_mul] at hmul2
    change _ ≤ 1+l*e
    omega

#print axioms basic_high_attachment
#print axioms attachments_double_count
#print axioms degree_excess_attachment
end Unshardable

namespace Unshardable
open scoped BigOperators
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V] [DecidableEq M] [DecidableEq V]

theorem minimum_length_two_redundant (S : M → Finset V) (l r : ℕ)
    (hS : ∀ i, (S i).card ≤ l) (hn : Fintype.card V = Fintype.card M+r)
    (hl : 3 ≤ l) (hr : 2 ≤ r) (hk : 0 < Fintype.card M)
    (hHit : ∀ E : Finset V, E.card = r+1 → (l-1)*(r+1) ≤ (affected S E).card) :
    (l*r)*((l-1)^2+1) ≤ Fintype.card V := by
  classical
  let L := (Finset.univ : Finset V).filter (fun v => degrees S v ≤ l-1)
  let H := (Finset.univ : Finset V) \ L
  let B := affected S L
  let e := ∑ v∈H, (degrees S v-l)
  let delta := l*Fintype.card M - ∑ v, degrees S v
  let q := (l-1)^2+1
  obtain ⟨hLow,hL,hdeg,hdis⟩ := low_structure S l r hS hn hl (by omega) hk hHit
  change r+1 ≤ L.card at hLow
  change l*r ≤ L.card at hL
  change ∀ v∈L, degrees S v = l-1 at hdeg
  change (L : Set V).PairwiseDisjoint (incidence S) at hdis
  have hdegh (v : V) (hv : v ∈ H) : l ≤ degrees S v := by
    have H : ¬degrees S v ≤ l-1 := fun h =>
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    omega
  have hCard : H.card + L.card = Fintype.card V := by
    rw [show H=(Finset.univ:Finset V)\L from rfl,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
  have hSumL : ∑ v∈L, degrees S v = (l-1)*L.card := by
    rw [Finset.sum_congr rfl hdeg]
    simp [Nat.mul_comm]
  have hSumH : ∑ v∈H, degrees S v = l*H.card + e := by
    unfold e
    calc
      _ = ∑ v∈H, (l+(degrees S v-l)) := by
        apply Finset.sum_congr rfl
        intro v hv
        have := hdegh v hv
        omega
      _ = _ := by simp [Finset.sum_add_distrib,Nat.mul_comm]
  have hMass : (∑ v, degrees S v) + L.card = l*Fintype.card V+e := by
    have hsplit : (∑ v∈H, degrees S v)+(∑ v∈L, degrees S v)=∑ v, degrees S v :=
      Finset.sum_sdiff (Finset.subset_univ L)
    have hh : (l-1)*L.card+L.card=l*L.card := by
      calc
        _ = ((l-1)+1)*L.card := by simp [Nat.add_mul]
        _ = _ := by rw [Nat.sub_add_cancel (show 1≤l by omega)]
    have hg : l*H.card+l*L.card=l*Fintype.card V := by rw [← Nat.mul_add,hCard]
    omega
  have hDelta : delta + (∑ v, degrees S v) = l*Fintype.card M := by
    exact Nat.sub_add_cancel (degree_budget S l hS)
  have hEq : L.card = l*r + e + delta := by
    have htotal : l*Fintype.card V = l*Fintype.card M + l*r := by rw [hn,Nat.mul_add]
    omega
  have hB : B.card=(l-1)*L.card := by
    rw [show B=affected S L from rfl,affected,Finset.card_biUnion hdis]
    exact hSumL
  have upper : (∑ v∈H, (incidence S v ∩ B).card) ≤ H.card+l*e := by
    calc
      _ ≤ ∑ v∈H, (1+l*(degrees S v-l)) := by
        apply Finset.sum_le_sum
        intro v hv
        exact degree_excess_attachment S l r hl hr L (by omega) hdeg hHit v
          (Finset.mem_sdiff.mp hv).2 (hdegh v hv)
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum,e]
  have hco (i : M) : (S i).card ≤ (S i ∩ H).card+1 := by
    have hleft : (S i ∩ L).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu w hw
      by_cases he : u=w
      · exact he
      exfalso
      have hnot := hdis (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hw).2 he
      have hu' : i∈incidence S u := by simp [incidence,(Finset.mem_inter.mp hu).1]
      have hw' : i∈incidence S w := by simp [incidence,(Finset.mem_inter.mp hw).1]
      exact (Finset.not_disjoint_iff.mpr ⟨i,hu',hw'⟩) hnot
    have he : S i ∩ H = S i \ (S i ∩ L) := by ext v; simp [H]
    rw [he, Finset.card_sdiff (Finset.inter_subset_left)]
    omega
  have hlower : l*B.card ≤ (∑ i∈B, (S i).card)+delta := by
    let P := (Finset.univ : Finset M) \ B
    have hPC : P.card+B.card=Fintype.card M := by
      rw [show P=(Finset.univ:Finset M)\B from rfl, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    have hsum : (∑ i∈P, (S i).card) ≤ l*P.card := by
      simpa [Nat.mul_comm] using
        (Finset.sum_le_sum (s := P) (f := fun i => (S i).card) (g := fun _ => l) (fun i _ => hS i))
    have hsplit : (∑ i∈P, (S i).card)+(∑ i∈B, (S i).card)=∑ v, degrees S v := by
      rw [degree_sum]
      exact Finset.sum_sdiff (Finset.subset_univ B)
    have hh : l*P.card+l*B.card=l*Fintype.card M := by rw [← Nat.mul_add,hPC]
    omega
  have hsumB : (∑ i∈B, (S i).card) ≤ (∑ i∈B,(S i∩H).card)+B.card := by
    simpa [Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := B) (f := fun i => (S i).card)
        (g := fun i => (S i∩H).card+1) (fun i _ => hco i))
  rw [attachments_double_count S H B] at upper
  have hCoeff : l*B.card+L.card = q*L.card+B.card := by
    rw [hB]
    dsimp [q]
    calc
      _ = ((l-1)+1) * ((l-1)*L.card)+L.card := by
        rw [Nat.sub_add_cancel (show 1≤l by omega)]
      _ = _ := by ring
  have hq : l≤q := by
    have H := Nat.mul_le_mul_right (l-1) (show 1≤l-1 by omega)
    rw [Nat.one_mul] at H
    dsimp [q]
    rw [pow_two]
    omega
  have hqq : 1≤q := by omega
  have hcE := Nat.mul_le_mul_right e hq
  have hcD := Nat.mul_le_mul_right delta hqq
  have hFinal : q*L.card = q*(l*r)+q*e+q*delta := by
    rw [hEq, Nat.mul_add,Nat.mul_add]
  rw [Nat.mul_comm (l*r) q]
  omega

#print axioms minimum_length_two_redundant
end Unshardable

namespace Unshardable
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V] [DecidableEq M] [DecidableEq V]

theorem sharp_gap_requires_length (C : (M→A)→V→A) (l r : ℕ)
    (hA : 1<Fintype.card A) (hLocal : Locality C l)
    (hn : Fintype.card V = Fintype.card M+r)
    (hl : 3≤l) (hr : 2≤r) (hk : 0<Fintype.card M)
    (hGap : GapAt C ((l-1)*(r+1))) :
    (l*r)*((l-1)^2+1) ≤ Fintype.card V := by
  classical
  choose S hs hS using hLocal
  apply minimum_length_two_redundant S l r hs hn hl hr hk
  intro E hE
  let T := (Finset.univ : Finset V) \ E
  have hT : T.card = Fintype.card M-1 := by
    simp [T,Finset.card_sdiff (Finset.subset_univ E),hE,hn]
    omega
  have hcap := determined_card_le C T hA
  have hg := hGap T (by omega)
  have hcov := Finset.card_le_card (not_determined_sub_affected C S hS E)
  rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ] at hcov
  exact hg.trans hcov

theorem six_with_three_reads_requires_thirty {A : Type*} [Fintype A]
    {k n : ℕ} (hk : 0<k) (hn : n=k+2)
    (C : (Fin k→A)→Fin n→A) (hA : 1<Fintype.card A)
    (hLocal : Locality C 3) (hGap : GapAt C 6) : 30≤n := by
  have H := sharp_gap_requires_length C 3 2 hA hLocal (by simpa using hn)
    (by decide) (by decide) (by simpa using hk) hGap
  simpa using H

#print axioms sharp_gap_requires_length
#print axioms six_with_three_reads_requires_thirty
end Unshardable
