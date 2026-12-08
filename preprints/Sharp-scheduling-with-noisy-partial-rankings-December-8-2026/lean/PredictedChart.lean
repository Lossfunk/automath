import OnlinePolicy
import NoisyAverage

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal
open RankTransfer RankTransfer.Ordinal RankTransfer.Optimal

def pSet (T : Finset ℕ) (o : Equiv.Perm ℕ) := T.map o.toEmbedding
lemma pSet_card (T : Finset ℕ) (o : Equiv.Perm ℕ) : (pSet T o).card=T.card := card_map _
lemma pSet_delete (T : Finset ℕ) (o : Equiv.Perm ℕ) (j : ℕ) :
    pSet (T.erase j) o = (pSet T o).erase (o j) := by
  exact map_erase _ _ _

def predTime (T : Finset ℕ) (o : Equiv.Perm ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  listSizes (pSet T o) (x ∘ o.symm) (i+1)
def mixFor (o : Equiv.Perm ℕ) (x : ℕ → ℝ) (I : Finset ℕ) (j : ℕ) : ℝ :=
  realMixed I.card (predTime I o x) (x j)
def invPred (o : Equiv.Perm ℕ) (x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if o i<o j then max (x i-x j) 0 else 0

variable {T : Finset ℕ} {m : ℕ}

def predID (hT : T.card=m) (o : Equiv.Perm ℕ) (i : Fin m) : ℕ :=
  o.symm ((pSet T o).orderEmbOfFin ((pSet_card T o).trans hT) i)

lemma pred_mem (hT : T.card=m) (o : Equiv.Perm ℕ) (i : Fin m) : predID hT o i∈T := by
  have hm := orderEmbOfFin_mem (pSet T o) ((pSet_card T o).trans hT) i
  unfold pSet at hm
  obtain ⟨j,hj,he⟩ := mem_map.mp hm
  unfold predID pSet
  rw [←he]
  simpa using hj

lemma pred_inj (hT : T.card=m) (o : Equiv.Perm ℕ) : Function.Injective (predID hT o) :=
  o.symm.injective.comp ((pSet T o).orderEmbOfFin ((pSet_card T o).trans hT)).injective

lemma pred_order (hT : T.card=m) (o : Equiv.Perm ℕ) {i j : Fin m} :
    o (predID hT o i)<o (predID hT o j) ↔ i<j := by
  unfold predID
  simp only [Equiv.apply_symm_apply]
  exact ((pSet T o).orderEmbOfFin ((pSet_card T o).trans hT)).lt_iff_lt

lemma sum_pred (hT : T.card=m) (o : Equiv.Perm ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ T,f j) = ∑ i : Fin m, f (predID hT o i) := by
  calc
    _ = ∑ j ∈ pSet T o, (f ∘ o.symm) j := by simp [pSet,Function.comp_def]
    _ = _ := (index_sum ((pSet_card T o).trans hT) (f ∘ o.symm)).symm

def rankIx (hT : T.card=m) (o : Equiv.Perm ℕ) (i : Fin m) : Fin m :=
  (T.orderIsoOfFin hT).symm ⟨predID hT o i,pred_mem hT o i⟩

def chartRank (hT : T.card=m) (o : Equiv.Perm ℕ) (i : ℕ) : ℕ :=
  if hi : i<m then m-(rankIx hT o ⟨i,hi⟩).val else 0

def chartVal (T : Finset ℕ) (m : ℕ) (x : ℕ → ℝ) (r : ℕ) : ℝ :=
  listSizes T x (max 1 (m+1-r))

lemma chartR_range (hT : T.card=m) (o : Equiv.Perm ℕ) {i : ℕ} (hi : i<m) :
    1≤chartRank hT o i ∧ chartRank hT o i≤m := by
  unfold chartRank
  rw [dif_pos hi]
  have h := (rankIx hT o ⟨i,hi⟩).isLt
  omega

lemma chartR_inj (hT : T.card=m) (o : Equiv.Perm ℕ) {i j : ℕ} (hi : i<m) (hj : j<m)
    (he : chartRank hT o i=chartRank hT o j) : i=j := by
  unfold chartRank at he
  rw [dif_pos hi,dif_pos hj] at he
  have h1 := (rankIx hT o ⟨i,hi⟩).isLt
  have h2 := (rankIx hT o ⟨j,hj⟩).isLt
  have hr : rankIx hT o ⟨i,hi⟩ = rankIx hT o ⟨j,hj⟩ := by
    apply Fin.ext
    omega
  unfold rankIx at hr
  have hp := (T.orderIsoOfFin hT).symm.injective hr
  have heq := pred_inj hT o (congrArg Subtype.val hp)
  exact congrArg Fin.val heq

lemma chartV_zero (hT : T.card=m) (x : ℕ → ℝ) : chartVal T m x 0=0 := by
  unfold chartVal
  rw [Nat.sub_zero,max_eq_right (by omega),sizes_zero hT]

lemma chartV_mono (hT : T.card=m) (x : ℕ → ℝ)
    (hx : ∀ j∈T,0≤x j) (ha : Antitone x) : Monotone (chartVal T m x) := by
  intro i j h
  unfold chartVal
  apply sizes_desc hT x hx ha <;> omega

lemma chart_val (hT : T.card=m) (o : Equiv.Perm ℕ) (x : ℕ → ℝ) (i : Fin m) :
    chartVal T m x (chartRank hT o i.val)=x (predID hT o i) := by
  unfold chartVal chartRank
  rw [dif_pos i.isLt]
  let k := rankIx hT o i
  change listSizes T x (max 1 (m+1-(m-k.val))) = _
  have hk := k.isLt
  rw [show max 1 (m+1-(m-k.val))=k.val+1 by omega,listSizes_eq hT x k]
  congr 1
  unfold k rankIx
  rw [←coe_orderIsoOfFin_apply]
  simp

lemma delete_predTime {B : ℕ} (hT : T.card=B+1) (o : Equiv.Perm ℕ)
    (x : ℕ → ℝ) (j : Fin (B+1)) {i : ℕ} (hi : i<B) :
    predTime (T.erase (predID hT o j)) o x i =
      x (predID hT o ⟨if j.val ≤ i then i+1 else i,by split_ifs <;> omega⟩) := by
  let U := pSet T o
  have hU : U.card=B+1 := (pSet_card T o).trans hT
  let u := U.orderEmbOfFin hU j
  have hu : o (predID hT o j) = u := by simp [u,predID,hU,U]
  have hj : j.val<(ordered U).length := by simp [ordered,hU]
  have hju : (ordered U)[j.val] = u := (orderEmbOfFin_apply U hU j).symm
  have hlen : ((ordered U).eraseIdx j.val).length = B := by
     have h := List.length_eraseIdx_add_one hj
     have hz := ordered_size hU
     omega
  unfold predTime
  rw [pSet_delete,hu]
  change listSizes (U.erase u) (x ∘ o.symm) (i+1) = _
  unfold listSizes
  have hh := ordered_delete_value (x ∘ o.symm) hj (by simpa [hlen] using hi)
  rw [hju] at hh
  rw [hh]
  let k : Fin (B+1) := ⟨if j.val ≤ i then i+1 else i,by split_ifs <;> omega⟩
  have he := listSizes_eq hU (x ∘ o.symm) k
  have hread : deleted (valueOf (ordered U) (x ∘ o.symm)) (j.val+1) (i+1) =
      listSizes U (x ∘ o.symm) (k.val+1) := by
    unfold deleted
    by_cases hk : j.val ≤ i
    · rw [if_pos (by omega)]
      simp [k,hk,listSizes]
    · rw [if_neg (by omega)]
      simp [k,hk,listSizes]
  rw [hread,he]
  rfl

lemma chart_after_deletion {B : ℕ} (hT : T.card=B+1) (o : Equiv.Perm ℕ)
    (x : ℕ → ℝ) (j : Fin (B+1)) {i : ℕ} (hi : i<B) :
    predTime (T.erase (predID hT o j)) o x i =
     chartVal T (B+1) x (gone (chartRank hT o) j.val i) := by
  rw [delete_predTime hT o x j hi]
  unfold gone
  by_cases hk : j.val ≤ i
  · simp only [if_pos hk]
    exact (chart_val hT o x ⟨i+1,by omega⟩).symm
  · simp only [if_neg hk]
    exact (chart_val hT o x ⟨i,by omega⟩).symm

#print axioms chart_after_deletion
end RankTransfer.NoisyOrdinal
