import OrdinalLayers

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.Ordinal
open RankTransfer RankTransfer.Optimal

lemma upper_linear (n r s j : ℕ) (w : ℕ → ℝ) (a : ℕ → ℕ → ℝ) :
    upper (fun u => ∑ l ∈ range n, w l*a l u) r s j =
      ∑ l ∈ range n, w l*upper (a l) r s j := by
  unfold upper
  split_ifs <;> simp [mul_add,sum_add_distrib]

lemma total_upper_linear (B n : ℕ) (rr : Bool) (w : ℕ → ℝ) (a : ℕ → ℕ → ℝ) :
    (∑ i ∈ range B, ∑ j ∈ range (B+1),
      upper (fun u => ∑ l ∈ range n, w l*a l u) (i+1) (capped (B+1) rr i) (j+1)) =
      ∑ l ∈ range n, w l*(∑ i ∈ range B, ∑ j ∈ range (B+1),
        upper (a l) (i+1) (capped (B+1) rr i) (j+1)) := by
  simp only [upper_linear,mul_sum]
  calc
    _ = ∑ i ∈ range B, ∑ l ∈ range n, ∑ j ∈ range (B+1), w l * upper (a l) (i+1) (capped (B+1) rr i) (j+1) := by
      apply sum_congr rfl
      intro i hi
      exact sum_comm
    _ = _ := sum_comm

lemma cert_linear (B n : ℕ) (w : ℕ → ℝ) (a : ℕ → ℕ → ℝ) :
    DeletionCert B (fun u => ∑ l ∈ range n, w l*a l u) =
      ∑ l ∈ range n, w l*DeletionCert B (a l) := by
  unfold DeletionCert ordExtra
  rw [total_upper_linear,total_upper_linear]
  let U := fun rr l => ∑ i ∈ range B, ∑ j ∈ range (B+1), upper (a l) (i+1) (capped (B+1) rr i) (j+1)
  change (3*(∑ l ∈ range n, w l*U true l)+13*(∑ l ∈ range n, w l*U false l)+
     3*((∑ l ∈ range n, w l*a l 2)+(∑ l ∈ range n, w l*a l 3)))/16 =
     ∑ l ∈ range n, w l*((3*U true l+13*U false l+3*(a l 2+a l 3))/16)
  simp only [div_eq_mul_inv, mul_sum, sum_mul, ←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  ring

lemma cert_eq (B : ℕ) (a b : ℕ → ℝ) (hB : 3 ≤ B)
    (h : ∀ i, 1 ≤ i → i ≤ B+2 → a i=b i) :
    DeletionCert B a = DeletionCert B b := by
  have hh (rr : Bool) :
      (∑ i ∈ range B, ∑ j ∈ range (B+1), upper a (i+1) (capped (B+1) rr i) (j+1)) =
      ∑ i ∈ range B, ∑ j ∈ range (B+1), upper b (i+1) (capped (B+1) rr i) (j+1) := by
    apply sum_congr rfl
    intro i hi0
    have hi := mem_range.mp hi0
    have hcap := min_le_left (B+1) (rawCut rr i)
    change capped (B+1) rr i ≤ B+1 at hcap
    apply sum_congr rfl
    intro j hj0
    have hj := mem_range.mp hj0
    unfold upper
    rw [h (i+2) (by omega) (by omega),h (i+1) (by omega) (by omega),
      h (capped (B+1) rr i+1) (by omega) (by omega),h (j+1) (by omega) (by omega)]
  simp only [DeletionCert,hh,ordExtra,h 2 (by omega) (by omega),h 3 (by omega) (by omega)]

theorem cert_bound {B : ℕ} (hB : 3 ≤ B) (b : ℕ → ℝ) (hz : b (B+2)=0)
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ B+1 → b (i+1) ≤ b i) :
    DeletionCert B b ≤ RankTransfer.Optimal.envelope (B+1) b := by
  let w := fun j : ℕ => b (j+1)-b (j+2)
  let a := fun j : ℕ => RankTransfer.Optimal.layer (j+1)
  let d := fun u : ℕ => ∑ j ∈ range (B+1), w j*a j u
  have hd : ∀ i, 1 ≤ i → i ≤ B+2 → b i=d i := by
    intro i hi hi'
    dsimp [d,w,a]
    rw [RankTransfer.Optimal.layer_sum (B+1) i b hi]
    by_cases hp : i ≤ B+1
    · simp [hp,hz]
    · have he : i=B+2 := by omega
      simp [hp,he,hz]
  have hc := cert_eq B b d hB hd
  have he : RankTransfer.Optimal.envelope (B+1) b = RankTransfer.Optimal.envelope (B+1) d := by
    unfold RankTransfer.Optimal.envelope
    apply sum_congr rfl
    intro i hi
    have hii := mem_range.mp hi
    rw [hd (i+1) (by omega) (by omega)]
  rw [hc,he,cert_linear,RankTransfer.Optimal.envelope_sum]
  apply sum_le_sum
  intro j hj
  have h := mem_range.mp hj
  exact mul_le_mul_of_nonneg_left (deletion_layer (by omega)) (sub_nonneg.mpr (hb _ (by omega) (by omega)))

-- Service of the final ranked job alone up to p, then service in lockstep with
-- the unranked jobs. If an unranked job finishes at p, it does so before
-- entering this phase. The condition p ≤ a holds for exact ranks.
def finalRR (a b p : ℝ) : ℝ := if b ≤ p then b else 2*min a b

def ordCost (B : ℕ) (rr : Bool) (i : ℕ) (a : ℕ → ℝ) (b : ℝ) : ℝ :=
  if rr = true ∧ i=0 then finalRR (a 1) b (a 3)
  else mixed (a (i+1)) b (a (capped (B+1) rr i))

lemma rr_pair_bound {B j : ℕ} (hB : 3 ≤ B) (hj : 1 ≤ j) (hjm : j ≤ B+1) (b : ℕ → ℝ)
    (hb : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ B+2 → b j ≤ b i)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ B+2 → 0 ≤ b i) :
    finalRR (deleted b j 1) (b j) (deleted b j 3) ≤ upper b 1 1 j + (if 1<j ∧ j ≤ 3 then b j else 0) := by
  unfold finalRR upper deleted
  by_cases h1 : j ≤ 1
  · have he : j=1 := by omega
    subst j
    norm_num
    have hba := hb 1 2 (by omega) (by omega) (by omega)
    have hp4 := hb 2 4 (by omega) (by omega) (by omega)
    rw [min_eq_left hba]
    split_ifs with hz
    · linarith [hp 2 (by omega) (by omega)]
    · linarith
  · simp only [if_neg h1]
    by_cases h3 : j ≤ 3
    · have ha := hb 1 j (by omega) (by omega) (by omega)
      rw [if_pos h3,if_pos (show 1 < j ∧ j ≤ 3 by omega),min_eq_right ha]
      split_ifs <;> linarith [hp j hj (by omega)]
    · have ha := hb 3 j (by omega) (by omega) (by omega)
      rw [if_neg h3,if_pos ha,if_neg (show ¬ (1 < j ∧ j ≤ 3) by omega),add_zero]

lemma branch_sum_le {B : ℕ} (hB : 3 ≤ B) (rr : Bool) (b : ℕ → ℝ)
    (hb : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ B+2 → b j ≤ b i)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ B+2 → 0 ≤ b i) :
    (∑ i ∈ range B, ∑ j ∈ range (B+1),
        ordCost B rr i (deleted b (j+1)) (b (j+1))) ≤ (∑ i ∈ range B, ∑ j ∈ range (B+1),
        upper b (i+1) (capped (B+1) rr i) (j+1)) + (if rr then ordExtra b else 0) := by
  let E := fun i j : ℕ => if rr ∧ i=0 ∧ 1<j+1 ∧ j+1 ≤ 3 then b (j+1) else 0
  have hx : (∑ i ∈ range B, ∑ j ∈ range (B+1), E i j) =
      (if rr then ordExtra b else 0) := by
    cases rr with
    | false => simp [E]
    | true =>
        simp only [Bool.true_eq,if_true]
        rw [sum_eq_single 0]
        · simp only [E,Bool.true_eq,true_and]
          rw [←sum_filter]
          have hf : (range (B+1)).filter (fun j => 1<j+1 ∧ j+1 ≤ 3) = {1,2} := by
            ext j
            simp only [mem_filter,mem_range,mem_insert,mem_singleton]
            omega
          rw [hf]
          norm_num [ordExtra]
        · intro i hi hnot
          simp [E,hnot]
        · intro hn
          exact False.elim (hn (mem_range.mpr (by omega)))
  rw [←hx, ←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hii := mem_range.mp hi
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hjj := mem_range.mp hj
  cases rr with
  | false =>
      simpa [ordCost,E] using
        (mixed_le_upper (r := i+1) (s := capped (B+1) false i) (j := j+1)
          (by omega) (by omega) (by omega) (cap_ge false (by omega))
          (min_le_left _ _) hb hp)
  | true =>
      by_cases h0 : i=0
      · subst i
        simpa [ordCost,E,capped,rawCut,show 1≤B+1 by omega] using
          rr_pair_bound hB (show 1 ≤ j + 1 by omega) (show j + 1 ≤ B + 1 by omega) b hb hp
      · simpa [ordCost,E,h0] using
          (mixed_le_upper (r := i+1) (s := capped (B+1) true i) (j := j+1)
            (by omega) (by omega) (by omega) (cap_ge true (by omega))
            (min_le_left _ _) hb hp)

theorem ord_delete_envelope (B : ℕ) (hB : 3 ≤ B) (b : ℕ → ℝ)
    (hz : b (B+2)=0)
    (hb : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ B+2 → b j ≤ b i)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ B+2 → 0 ≤ b i) :
    (3*(∑ i ∈ range B, ∑ j ∈ range (B+1),
        ordCost B true i (deleted b (j+1)) (b (j+1)))+
     13*(∑ i ∈ range B, ∑ j ∈ range (B+1),
        ordCost B false i (deleted b (j+1)) (b (j+1))))/16 ≤ RankTransfer.Optimal.envelope (B+1) b := by
  apply le_trans _ (cert_bound hB b hz (fun i hi hi' => hb i (i+1) hi (by omega) (by omega)))
  have ht := branch_sum_le hB true b hb hp
  have hf := branch_sum_le hB false b hb hp
  dsimp at ht hf
  unfold DeletionCert
  linarith

#print axioms ord_delete_envelope
end RankTransfer.Ordinal
