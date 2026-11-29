import SharperLength

open Finset
open scoped BigOperators
namespace Unshardable
set_option linter.unusedSectionVars false
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V] [DecidableEq M] [DecidableEq V]

theorem general_no_shared_unattached (S : M → Finset V) (r : ℕ) (hr : 3 ≤ r)
    (L : Finset V) (hL : r - 1 ≤ L.card) (hdeg : ∀ v∈L, degrees S v = 2)
    (hHit : ∀ E : Finset V, E.card = r + 1 → 2 * (r + 1) ≤ (affected S E).card)
    (x y : V) (hxy : x ≠ y) (hx : x ∉ L) (hy : y ∉ L)
    (hdx : degrees S x = 3) (hdy : degrees S y = 3)
    (ax : (incidence S x ∩ affected S L).Nonempty)
    (ay : (incidence S y ∩ affected S L).Nonempty)
    (i : M) (hix : i ∈ incidence S x) (hiy : i ∈ incidence S y)
    (hi : i ∉ affected S L) : False := by
  classical
  obtain ⟨j,hj⟩ := ax
  obtain ⟨k,hk⟩ := ay
  obtain ⟨u,hu,huj⟩ := (mem_affected S L j).mp (Finset.mem_inter.mp hj).2
  obtain ⟨v,hv,hvk⟩ := (mem_affected S L k).mp (Finset.mem_inter.mp hk).2
  obtain ⟨P,hpair,hPL,hP⟩ := Finset.exists_subsuperset_card_eq
    (show ({u,v}:Finset V) ⊆ L by simp [hu,hv,Finset.insert_subset_iff])
    ((Finset.card_insert_le _ _).trans (by simp; omega)) hL
  have hxP : x ∉ P := fun h => hx (hPL h)
  have hyP : y ∉ P := fun h => hy (hPL h)
  have hyxP : y ∉ insert x P := by simp [hxy.symm,hyP]
  have hE : (insert y (insert x P)).card = r + 1 := by simp [hyxP,hxP,hP]; omega
  have hp : (affected S P).card ≤ 2 * (r - 1) := (affected_card_le S P).trans (by
    rw [Finset.sum_congr rfl (fun z hz => hdeg z (hPL hz))]
    simp [hP,Nat.mul_comm])
  have hjP : j ∈ affected S P :=
    (mem_affected S P j).mpr ⟨u,hpair (by simp),huj⟩
  have hkP : k ∈ affected S P :=
    (mem_affected S P k).mpr ⟨v,hpair (by simp),hvk⟩
  have hxI : 1 ≤ (incidence S x ∩ affected S P).card :=
    Finset.card_pos.mpr ⟨j,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hj).1,hjP⟩⟩
  have hki : k ≠ i := fun h => hi (h ▸ (Finset.mem_inter.mp hk).2)
  have hyI : 2 ≤ (incidence S y ∩ (incidence S x ∪ affected S P)).card := by
    have hsub : ({k,i}:Finset M) ⊆ incidence S y ∩ (incidence S x ∪ affected S P) := by
      simp [(Finset.mem_inter.mp hk).1,hkP,hix,hiy,Finset.insert_subset_iff]
    simpa [Finset.card_pair hki] using Finset.card_le_card hsub
  have h1 := Finset.card_union_add_card_inter (incidence S x) (affected S P)
  have h2 := Finset.card_union_add_card_inter (incidence S y) (incidence S x ∪ affected S P)
  change _ + _ = degrees S x + _ at h1
  change _ + _ = degrees S y + _ at h2
  have hb := hHit _ hE
  change 2 * (r + 1) ≤ ((insert y (insert x P)).biUnion (incidence S)).card at hb
  rw [Finset.biUnion_insert,Finset.biUnion_insert] at hb
  change 2 * (r + 1) ≤ (incidence S y ∪ (incidence S x ∪ affected S P)).card at hb
  omega

#print axioms general_no_shared_unattached

theorem three_reads_minimum_support (S : M → Finset V) (r : ℕ) (hr3 : 3 ≤ r)
    (hS : ∀ i, (S i).card ≤ 3) (hn : Fintype.card V = Fintype.card M+r)
    (hk : 0 < Fintype.card M)
    (hHit : ∀ E : Finset V, E.card = r + 1 → 2 * (r + 1) ≤ (affected S E).card) :
    31*r ≤ Fintype.card V := by
  classical
  let l := 3
  have hl : 3 ≤ l := by decide
  have hr : 2 ≤ r := by omega
  let L := (Finset.univ : Finset V).filter (fun v => degrees S v ≤ l-1)
  let H := (Finset.univ : Finset V) \ L
  let B := affected S L
  let e := ∑ v∈H, (degrees S v-l)
  let delta := l*Fintype.card M - ∑ v, degrees S v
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

  let T := H.filter (fun v => degrees S v = 3 ∧ (incidence S v ∩ B).Nonempty)
  have hCon (v : V) (hv : v ∈ H) :
      (incidence S v ∩ B).card ≤ (if v ∈ T then 1 else 0) + 4*(degrees S v-l) := by
    have hvL := (Finset.mem_sdiff.mp hv).2
    have hd := hdegh v hv
    by_cases hd3 : degrees S v = 3
    · by_cases hne : (incidence S v ∩ B).Nonempty
      · have hvt : v ∈ T := by simp [T,hv,hd3,hne]
        have hb := basic_high_attachment S l r hr L (by omega) hdeg hHit v hvL hd3
        simpa [hvt,l,hd3] using hb
      · have hz := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [hz]
    · have hb := degree_excess_attachment S l r hl hr L (by omega) hdeg hHit v hvL hd
      change (incidence S v ∩ B).card ≤ _ at hb
      dsimp [l] at *
      omega
  have hCount : (∑ v∈H,(incidence S v∩B).card) ≤ T.card+4*e := by
    calc
      _ ≤ ∑ v∈H, ((if v ∈ T then 1 else 0 : ℕ)+4*(degrees S v-l)) :=
        Finset.sum_le_sum hCon
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter]
        have heT : H.filter (fun v => v ∈ T) = T :=
          by ext v; simp [T, and_assoc]
        rw [heT]
        simp [e]
  have hCountB := attachments_double_count S H B
  have hbSum : 3*B.card ≤ (∑ i∈B, (S i).card)+delta := hlower
  have hTmass : 4*L.card ≤ T.card+4*e+delta := by
    change B.card = 2*L.card at hB
    omega
  let U := fun v : V => incidence S v \ B
  have hU (v : V) (hv : v ∈ T) : (U v).card = 2 := by
    obtain ⟨hvH, hd3, hne⟩ := Finset.mem_filter.mp hv
    have hvL := (Finset.mem_sdiff.mp hvH).2
    have hb := basic_high_attachment S l r hr L (by omega) hdeg hHit v hvL hd3
    have he : (incidence S v ∩ B).card = 1 := by
      have hp := Finset.card_pos.mpr hne
      change (incidence S v ∩ B).card ≤ 1 at hb
      omega
    have split : (U v).card+(incidence S v∩B).card=degrees S v := by
      have hs : U v = incidence S v \ (incidence S v∩B) := by
        ext i
        simp [U]
      rw [hs,Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left]
      rfl
    omega
  have hUd : (T : Set V).PairwiseDisjoint U := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨hxH,hdx,hax⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyH,hdy,hay⟩ := Finset.mem_filter.mp hy
    exact general_no_shared_unattached S r hr3 L (by omega) hdeg hHit x y hxy
      (Finset.mem_sdiff.mp hxH).2 (Finset.mem_sdiff.mp hyH).2 hdx hdy hax hay i
      (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hi).2
  have hUsub : T.biUnion U ⊆ Finset.univ \ B := by
    intro i hi
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hv).2⟩
  have hM := Finset.card_le_card hUsub
  rw [Finset.card_biUnion hUd, Finset.sum_congr rfl hU, Finset.sum_const, smul_eq_mul,
    Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ] at hM
  have hbM : B.card ≤ Fintype.card M := Finset.card_le_univ _
  change B.card = 2*L.card at hB
  change L.card = 3*r + e + delta at hEq
  omega

#print axioms three_reads_minimum_support
theorem optimal_gap_three_reads_requires_length (C : (M→A)→V→A) (r : ℕ) (hr3 : 3 ≤ r)
    (hA : 1<Fintype.card A) (hLocal : Locality C 3)
    (hn : Fintype.card V = Fintype.card M+r)
    (hk : 0<Fintype.card M)
    (hGap : GapAt C (2*(r+1))) :
    31*r ≤ Fintype.card V := by
  classical
  choose S hs hS using hLocal
  apply three_reads_minimum_support S r hr3 hs hn hk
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

theorem eight_with_three_reads_requires_93_general (C : (M→A)→V→A)
    (hA : 1<Fintype.card A) (hLocal : Locality C 3)
    (hn : Fintype.card V = Fintype.card M+3) (hk : 0<Fintype.card M)
    (hGap : GapAt C 8) : 93 ≤ Fintype.card V :=
  optimal_gap_three_reads_requires_length C 3 (by decide) hA hLocal hn hk hGap

#print axioms optimal_gap_three_reads_requires_length
#print axioms eight_with_three_reads_requires_93_general
end Unshardable
