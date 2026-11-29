import GeneralThreeReads

open Finset
open scoped BigOperators
namespace Unshardable
set_option linter.unusedSectionVars false
variable {M V : Type*} [Fintype M] [Fintype V] [DecidableEq M] [DecidableEq V]

theorem cap_add (S : M → Finset V) (P : Finset V) (x : V) (j : ℕ)
    (h : j ≤ (incidence S x ∩ affected S P).card) :
    (affected S (insert x P)).card + j ≤ (affected S P).card + degrees S x := by
  have hu := Finset.card_union_add_card_inter (incidence S x) (affected S P)
  change (incidence S x ∪ affected S P).card + _ = degrees S x + _ at hu
  have he : affected S (insert x P) = incidence S x ∪ affected S P := Finset.biUnion_insert
  rw [he]
  omega

theorem linked_parents_obstruction (S : M → Finset V) (r : ℕ) (hr : 4 ≤ r)
    (L : Finset V) (hL : r ≤ L.card) (hdeg : ∀ v∈L, degrees S v = 2)
    (hHit : ∀ E : Finset V, E.card = r + 1 → 2 * (r + 1) ≤ (affected S E).card)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hx : x ∉ L) (hy : y ∉ L) (hz : z ∉ L)
    (hdx : degrees S x = 3) (hdy : degrees S y = 3) (hdz : degrees S z = 3)
    (ay : (incidence S y ∩ affected S L).Nonempty)
    (az : (incidence S z ∩ affected S L).Nonempty)
    (i j : M) (hij : i ≠ j) (hix : i ∈ incidence S x) (hjx : j ∈ incidence S x)
    (hiy : i ∈ incidence S y) (hjz : j ∈ incidence S z) : False := by
  classical
  obtain ⟨u,hu⟩ := ay
  obtain ⟨v,hv⟩ := az
  obtain ⟨p,hp,hpu⟩ := (mem_affected S L u).mp (Finset.mem_inter.mp hu).2
  obtain ⟨q,hq,hqv⟩ := (mem_affected S L v).mp (Finset.mem_inter.mp hv).2
  have lows (P : Finset V) (hP : P ⊆ L) : (affected S P).card ≤ 2 * P.card := by
    apply (affected_card_le S P).trans
    rw [Finset.sum_congr rfl (fun t ht => hdeg t (hP ht))]
    simp [Nat.mul_comm]
  have ybound (P : Finset V) (hpP : p ∈ P) :
      (affected S (insert y P)).card + 1 ≤ (affected S P).card + degrees S y := by
    apply cap_add
    exact Finset.card_pos.mpr ⟨u,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1,
      (mem_affected S P u).mpr ⟨p,hpP,hpu⟩⟩⟩
  by_cases he : y=z
  · subst z
    obtain ⟨P,hpP,hPL,hP⟩ := Finset.exists_subsuperset_card_eq
      (show ({p}:Finset V) ⊆ L by simpa using hp) (by simp; omega) (by omega : r-1 ≤ L.card)
    have hvP : y ∉ P := fun ht => hy (hPL ht)
    have hxP : x ∉ insert y P := by simp [hxy,show x∉P from fun ht => hx (hPL ht)]
    have hEr : (insert x (insert y P)).card = r+1 := by simp [hxP,hvP,hP]; omega
    have hBoth : 2 ≤ (incidence S x ∩ affected S (insert y P)).card := by
      have hsub : ({i,j}:Finset M) ⊆ incidence S x ∩ affected S (insert y P) := by
        have ii : i ∈ affected S (insert y P) :=
          (mem_affected S _ i).mpr ⟨y,by simp,(Finset.mem_filter.mp hiy).2⟩
        have jj : j ∈ affected S (insert y P) :=
          (mem_affected S _ j).mpr ⟨y,by simp,(Finset.mem_filter.mp hjz).2⟩
        simp [ii,jj,hix,hjx,Finset.insert_subset_iff]
      simpa [Finset.card_pair hij] using Finset.card_le_card hsub
    have h1 := cap_add S (insert y P) x 2 hBoth
    have h2 := ybound P (hpP (by simp))
    have h3 := lows P hPL
    have h4 := hHit _ hEr
    omega
  · obtain ⟨P,hpq,hPL,hP⟩ := Finset.exists_subsuperset_card_eq
      (show ({p,q}:Finset V) ⊆ L by simp [hp,hq,Finset.insert_subset_iff])
      ((Finset.card_insert_le _ _).trans (by simp; omega)) (by omega : r-2 ≤ L.card)
    have hyP : y ∉ P := fun ht => hy (hPL ht)
    have hzP : z ∉ insert y P := by simp [Ne.symm he,show z∉P from fun ht => hz (hPL ht)]
    have hxP : x ∉ insert z (insert y P) := by
      simp [hxy,hxz,show x∉P from fun ht => hx (hPL ht)]
    have hEr : (insert x (insert z (insert y P))).card = r+1 := by
      simp [hxP,hzP,hyP,hP]; omega
    have hZ : 1 ≤ (incidence S z ∩ affected S (insert y P)).card :=
      Finset.card_pos.mpr ⟨v,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        (mem_affected S _ v).mpr ⟨q,Finset.mem_insert_of_mem (hpq (by simp)),hqv⟩⟩⟩
    have hBoth : 2 ≤ (incidence S x ∩ affected S (insert z (insert y P))).card := by
      have hsub : ({i,j}:Finset M) ⊆ incidence S x ∩ affected S (insert z (insert y P)) := by
        have ii : i ∈ affected S (insert z (insert y P)) :=
          (mem_affected S _ i).mpr ⟨y,by simp,(Finset.mem_filter.mp hiy).2⟩
        have jj : j ∈ affected S (insert z (insert y P)) :=
          (mem_affected S _ j).mpr ⟨z,by simp,(Finset.mem_filter.mp hjz).2⟩
        simp [ii,jj,hix,hjx,Finset.insert_subset_iff]
      simpa [Finset.card_pair hij] using Finset.card_le_card hsub
    have h1 := cap_add S (insert z (insert y P)) x 2 hBoth
    have h2 := cap_add S (insert y P) z 1 hZ
    have h3 := ybound P (hpq (by simp))
    have h4 := lows P hPL
    have h5 := hHit _ hEr
    omega

#print axioms linked_parents_obstruction

theorem three_reads_four_plus_redundant_support (S : M → Finset V) (r : ℕ) (hr4 : 4 ≤ r)
    (hS : ∀ i, (S i).card ≤ 3) (hn : Fintype.card V = Fintype.card M+r)
    (hk : 0 < Fintype.card M)
    (hHit : ∀ E : Finset V, E.card = r + 1 → 2 * (r + 1) ≤ (affected S E).card) :
    63*r ≤ Fintype.card V := by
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
  have mass (X : Finset M) : l*X.card ≤ (∑ i∈X, (S i).card)+delta := by
    let P := (Finset.univ : Finset M) \ X
    have hPC : P.card+X.card=Fintype.card M := by
      rw [show P=(Finset.univ:Finset M)\X from rfl, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    have hsum : (∑ i∈P, (S i).card) ≤ l*P.card := by
      simpa [Nat.mul_comm] using
        (Finset.sum_le_sum (s := P) (f := fun i => (S i).card) (g := fun _ => l) (fun i _ => hS i))
    have hsplit : (∑ i∈P, (S i).card)+(∑ i∈X, (S i).card)=∑ v, degrees S v := by
      rw [degree_sum]
      exact Finset.sum_sdiff (Finset.subset_univ X)
    have hh : l*P.card+l*X.card=l*Fintype.card M := by rw [← Nat.mul_add,hPC]
    omega
  have hsumB : (∑ i∈B, (S i).card) ≤ (∑ i∈B,(S i∩H).card)+B.card := by
    simpa [Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := B) (f := fun i => (S i).card)
        (g := fun i => (S i∩H).card+1) (fun i _ => hco i))

  let T := H.filter (fun v => degrees S v = 3 ∧ (incidence S v ∩ B).Nonempty)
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
    exact general_no_shared_unattached S r (by omega) L (by omega) hdeg hHit x y hxy
      (Finset.mem_sdiff.mp hxH).2 (Finset.mem_sdiff.mp hyH).2 hdx hdy hax hay i
      (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hi).2

  let R := T.biUnion U
  let J := H.filter (fun v => l < degrees S v)
  let O := H \ (T ∪ J)
  let A := fun v : V => (incidence S v ∩ B).card
  let D := fun v : V => (incidence S v ∩ R).card
  let a := ∑ v∈J, A v
  let c := ∑ v∈J, D v
  have hTH : T ⊆ H := Finset.filter_subset _ _
  have hJH : J ⊆ H := Finset.filter_subset _ _
  have hTJ : Disjoint T J := by
    apply Finset.disjoint_left.mpr
    intro v hvT hvJ
    have h1 := (Finset.mem_filter.mp hvT).2.1
    have h2 := (Finset.mem_filter.mp hvJ).2
    change 3 < degrees S v at h2
    omega
  have hPartition : O.card + T.card + J.card = H.card := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hTH hJH)
    rw [Finset.card_union_of_disjoint hTJ] at hh
    change O.card + (T.card + J.card) = _ at hh
    omega
  have hAh (v : V) (hvH : v ∈ H) :
      A v = (if v ∈ T then 1 else 0) + (if v ∈ J then A v else 0) := by
    by_cases hvJ : v∈J
    · have hvT : v∉T := fun hh => Finset.disjoint_left.mp hTJ hh hvJ
      simp [hvJ,hvT]
    · have h3 : degrees S v = 3 := by
        have hge := hdegh v hvH
        have hle : ¬ l < degrees S v := fun hh =>
          hvJ (Finset.mem_filter.mpr ⟨hvH,hh⟩)
        dsimp [l] at *
        omega
      by_cases hn : (incidence S v ∩ B).Nonempty
      · have hvt : v∈T := Finset.mem_filter.mpr ⟨hvH,h3,hn⟩
        have hc := basic_high_attachment S l r hr L (by omega) hdeg hHit v
          (Finset.mem_sdiff.mp hvH).2 h3
        have hp := Finset.card_pos.mpr hn
        change A v ≤ 1 at hc
        change 0 < A v at hp
        simp [hvt,hvJ]
        omega
      · have hvt : v∉T := fun hh => hn (Finset.mem_filter.mp hh).2.2
        simp [hvt,hvJ,A,Finset.not_nonempty_iff_eq_empty.mp hn]
  have hFilter (P : Finset V) (hP : P ⊆ H) : H.filter (· ∈ P) = P := by
    ext v
    exact ⟨fun hv => (Finset.mem_filter.mp hv).2,
      fun hv => Finset.mem_filter.mpr ⟨hP hv,hv⟩⟩
  have hA : (∑ v∈H, A v) = T.card + a := by
    rw [Finset.sum_congr rfl hAh,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
      hFilter T hTH,hFilter J hJH]
    simp [a]
  have hAsum := attachments_double_count S H B
  change (∑ v∈H, A v) = _ at hAsum
  have hAmass := mass B
  change 3*B.card ≤ _ at hAmass
  have hTmass : 4*L.card ≤ T.card+a+delta := by
    change B.card = 2*L.card at hB
    omega
  have hRcard : R.card = 2*T.card := by
    rw [show R=T.biUnion U from rfl,Finset.card_biUnion hUd,Finset.sum_congr rfl hU]
    simp [Nat.mul_comm]
  have hRB : Disjoint R B := by
    apply Finset.disjoint_left.mpr
    intro i hi hb
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_sdiff.mp hv).2 hb
  have hOcap (v : V) (hv : v∈O) : D v ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_cases hij : i = j
    · exact hij
    exfalso
    have hvH := (Finset.mem_sdiff.mp hv).1
    have hvNo := (Finset.mem_sdiff.mp hv).2
    have hv3 : degrees S v = 3 := by
      have hge := hdegh v hvH
      have hle : ¬ l < degrees S v := fun hh =>
        hvNo (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvH,hh⟩))
      dsimp [l] at *
      omega
    obtain ⟨x,hxT,hix⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hi).2
    obtain ⟨y,hyT,hjy⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hj).2
    obtain ⟨hxH,hx3,hxB⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hyH,hy3,hyB⟩ := Finset.mem_filter.mp hyT
    have hvx : v≠x := fun he => hvNo (Finset.mem_union_left _ (he.symm ▸ hxT))
    have hvy : v≠y := fun he => hvNo (Finset.mem_union_left _ (he.symm ▸ hyT))
    exact linked_parents_obstruction S r hr4 L (by omega) hdeg hHit hvx hvy
      (Finset.mem_sdiff.mp hvH).2 (Finset.mem_sdiff.mp hxH).2 (Finset.mem_sdiff.mp hyH).2
      hv3 hx3 hy3 hxB hyB i j hij (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hj).1
      (Finset.mem_sdiff.mp hix).1 (Finset.mem_sdiff.mp hjy).1
  have hDt (v : V) (hv : v∈T) : D v = 2 := by
    have he : incidence S v ∩ R = U v := by
      ext i
      constructor
      · intro hi
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).1,
          fun hb => Finset.disjoint_left.mp hRB (Finset.mem_inter.mp hi).2 hb⟩
      · intro hi
        exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi).1,
          Finset.mem_biUnion.mpr ⟨v,hv,hi⟩⟩
    exact (congrArg Finset.card he).trans (hU v hv)
  have hDl (v : V) (hv : v∈L) : D v = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨i,hi⟩
    have hiB : i∈B := (mem_affected S L i).mpr ⟨v,hv,(Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2⟩
    exact Finset.disjoint_left.mp hRB (Finset.mem_inter.mp hi).2 hiB
  have hDpt (v : V) : D v ≤
      (if v∈T then 2 else 0)+(if v∈O then 1 else 0)+(if v∈J then D v else 0) := by
    by_cases ht : v∈T
    · have hno : v∉O := by simp [O,ht]
      have hnJ : v∉J := fun hj => Finset.disjoint_left.mp hTJ ht hj
      simp [hDt v ht,ht,hno,hnJ]
    by_cases hj : v∈J
    · simp [ht,hj]
    by_cases ho : v∈H
    · have hv : v∈O := Finset.mem_sdiff.mpr ⟨ho,by simp [ht,hj]⟩
      simpa [hv,ht,hj] using hOcap v hv
    · have hv : v∈L := by simpa [H] using ho
      simp [hDl v hv]
  have hD : (∑ v, D v) ≤ 2*T.card + O.card + c := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun v _ => hDpt v)).trans_eq ?_
    simp [Finset.sum_add_distrib,← Finset.sum_filter,c,Nat.mul_comm]
  have hDsum := attachments_double_count S (Finset.univ : Finset V) R
  simp only [Finset.inter_univ] at hDsum
  change (∑ v, D v) = _ at hDsum
  have hDmass := mass R
  change 3*R.card ≤ _ at hDmass
  have hOC : 4*T.card ≤ O.card+c+delta := by omega
  have hJhi (v : V) (hv : v∈J) : l < degrees S v := (Finset.mem_filter.mp hv).2
  have hJcard : J.card ≤ e := by
    have hh : J.card ≤ ∑ v∈J,(degrees S v-l) := by
      simpa using (Finset.sum_le_sum (s := J) (f := fun _ => (1:ℕ))
        (g := fun v => degrees S v-l) (fun v hv => Nat.le_sub_of_add_le (by
          simpa [Nat.add_comm] using Nat.succ_le_of_lt (hJhi v hv))))
    exact hh.trans (Finset.sum_le_sum_of_subset hJH)
  have hCap : a+c ≤ 3*J.card+e := by
    unfold a c
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ v∈J, degrees S v := by
        apply Finset.sum_le_sum
        intro v hv
        have hDj : Disjoint (incidence S v ∩ B) (incidence S v ∩ R) := by
          apply Finset.disjoint_left.mpr
          intro i hi hj
          exact Finset.disjoint_left.mp hRB (Finset.mem_inter.mp hj).2 (Finset.mem_inter.mp hi).2
        have hsub : (incidence S v ∩ B) ∪ (incidence S v ∩ R) ⊆ incidence S v :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have hh := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hDj] at hh
        exact hh
      _ = ∑ v∈J, (3+(degrees S v-l)) := by
        apply Finset.sum_congr rfl
        intro v hv
        have hh := hJhi v hv
        change 3 < degrees S v at hh
        change degrees S v = 3+(degrees S v-3)
        omega
      _ ≤ _ := by
        have hh : (∑ v∈J, (degrees S v-l)) ≤ e := Finset.sum_le_sum_of_subset hJH
        simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
        omega
  change L.card = 3*r + e + delta at hEq
  omega

#print axioms three_reads_four_plus_redundant_support

variable {A : Type*} [Fintype A]

theorem optimal_gap_three_reads_length_four_plus (C : (M→A)→V→A) (r : ℕ) (hr4 : 4 ≤ r)
    (hA : 1<Fintype.card A) (hLocal : Locality C 3)
    (hn : Fintype.card V = Fintype.card M+r)
    (hk : 0<Fintype.card M)
    (hGap : GapAt C (2*(r+1))) :
    63*r ≤ Fintype.card V := by
  classical
  choose S hs hS using hLocal
  apply three_reads_four_plus_redundant_support S r hr4 hs hn hk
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

#print axioms optimal_gap_three_reads_length_four_plus
end Unshardable
