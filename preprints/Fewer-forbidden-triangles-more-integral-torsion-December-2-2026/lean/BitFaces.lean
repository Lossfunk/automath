import Init.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace BitFaces

def decode (n s : ℕ) : Finset ℕ := (Finset.range n).filter fun i => s.testBit i

def foldMask : List ℕ → ℕ
  | [] => 0
  | a::as => 2^a ||| foldMask as

theorem foldBits (s : List ℕ) (i : ℕ) : (foldMask s).testBit i = true ↔ i ∈ s := by
  induction s with
  | nil => simp [foldMask]
  | cons a as ih =>
    by_cases h : a=i
    · subst i; simp [foldMask,Nat.testBit_or,Nat.testBit_two_pow]
    · simp [foldMask,Nat.testBit_or,Nat.testBit_two_pow,ih,h,Ne.symm h]

noncomputable def encode (n : ℕ) (s : Finset ℕ) : ℕ := foldMask s.toList % 2^n

theorem decode_encode (n : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range n) :
    decode n (encode n s)=s := by
  ext i
  simp only [decode,encode, Finset.mem_filter,Finset.mem_range,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq,foldBits,Finset.mem_toList, and_self_left]
  exact ⟨fun h => h.2,fun h => ⟨Finset.mem_range.mp (hs h),h⟩⟩

theorem encode_lt (n : ℕ) (s : Finset ℕ) : encode n s < 2^n := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem bounded_eq_of_decode {n s t : ℕ} (hs : s<2^n) (ht : t<2^n)
    (h : decode n s=decode n t) : s=t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hn : i<n
  · have he : (s.testBit i=true) ↔ (t.testBit i=true) := by
      have hm := Finset.ext_iff.mp h i
      simpa only [decode,Finset.mem_filter,Finset.mem_range,hn,true_and] using hm
    cases ha : s.testBit i <;> cases hb : t.testBit i <;> simp_all
  · have hst : s<2^i := hs.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hn))
    have htt : t<2^i := ht.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hn))
    rw [Nat.testBit_lt_two_pow hst,Nat.testBit_lt_two_pow htt]

theorem union (n s t : ℕ) : decode n (s ||| t) = decode n s ∪ decode n t := by
  ext i
  simp [decode,Nat.testBit_or,and_or_left]

theorem erase {n s x : ℕ} (h : x ∈ decode n s) :
    decode n (s ^^^ (1 <<< x)) = (decode n s).erase x := by
  ext i
  obtain ⟨hn,hx⟩ := Finset.mem_filter.mp h
  simp only [decode,Finset.mem_filter,Nat.testBit_xor,Finset.mem_erase]
  have he : (1 <<< x) = 2^x := by simp [Nat.shiftLeft_eq]
  rw [he,Nat.testBit_two_pow]
  by_cases e : i=x
  · subst i
    simp [hx]
  · simp [e,Ne.symm e,and_comm]

theorem submask_iff {n s t : ℕ} (ht : t<2^n) :
    t &&& s = t ↔ decode n t ⊆ decode n s := by
  constructor
  · intro eq k hk
    have hb := congrArg (fun u : Nat => u.testBit k) eq
    change (t &&& s).testBit k = t.testBit k at hb
    rw [Nat.testBit_and] at hb
    obtain ⟨hn,he⟩ := Finset.mem_filter.mp hk
    rw [he,Bool.true_and] at hb
    exact Finset.mem_filter.mpr ⟨hn,hb⟩
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases he : t.testBit k=true
    · have hn : k<n := Nat.lt_of_not_ge (fun hge => by
        have hs : t < 2^k := ht.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hge)
        have hf := Nat.testBit_lt_two_pow hs
        rw [he] at hf
        contradiction)
      have hb : s.testBit k=true :=
        (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,he⟩))).2
      simp [he,hb]
    · have h0 : t.testBit k = false := Bool.eq_false_iff.mpr he
      simp [h0]

def powSum (l : List ℕ) := (l.map (fun a => 2^a)).sum

theorem powSum_small (l : List ℕ) (k : ℕ)
    (hs : l.Pairwise (· > ·)) (hb : ∀ j ∈ l,j<k) : powSum l < 2^k := by
  induction l generalizing k with
  | nil => exact Nat.two_pow_pos _
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    have h₁ : powSum l < 2^a := ih a hs.2 hs.1
    have h₂ : a+1 ≤ k := Nat.succ_le_of_lt (hb a (by simp))
    change 2^a + powSum l < 2^k
    calc
      _ < 2^(a+1) := by rw [Nat.pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h₂

theorem powSum_mask_sorted (l : List ℕ) (h : l.Pairwise (· > ·)) :
    powSum l = foldMask l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    have hb := powSum_small l a h.2 h.1
    have he := Nat.two_pow_add_eq_or_of_lt hb 1
    rw [Nat.mul_one] at he
    change (2^a+powSum l) = (2^a ||| foldMask l)
    rw [he,ih h.2]

theorem powSum_bits (l : List ℕ) (h : l.Nodup) (i : ℕ) :
    (powSum l).testBit i = true ↔ i ∈ l := by
  let L := l.mergeSort (fun a b => decide (b≤a))
  have ph : L.Perm l := List.mergeSort_perm ..
  have ps : L.Pairwise (fun a b => decide (b≤a)=true) := by
    exact List.sorted_mergeSort (le:=fun a b => decide (b≤a))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h2) (of_decide_eq_true h1)))
      (fun a b => by simp [le_total]) _
  have sd : L.Pairwise (· > ·) := by
    have nd := ph.nodup_iff.mpr h
    apply (List.pairwise_iff_getElem).mpr
    intro a b ha hb hab
    have w := of_decide_eq_true ((List.pairwise_iff_getElem.mp ps) a b ha hb hab)
    have hn := (List.pairwise_iff_getElem.mp nd) a b ha hb hab
    exact lt_of_le_of_ne w (Ne.symm hn)
  have he : powSum L = powSum l := (ph.map _).sum_eq
  rw [← he,powSum_mask_sorted L sd,foldBits,ph.mem_iff]

theorem foldMask_lt (ls : List ℕ) (n : ℕ) (h : ∀ a ∈ ls,a<n) :
    foldMask ls < 2^n := by
  induction ls with
  | nil => exact Nat.two_pow_pos _
  | cons a ls ih =>
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (h a (by simp)))
      (ih (fun b hb => h b (by simp [hb])))

theorem powSum_bounded (ls : List ℕ) (hn : ls.Nodup)
    (n : ℕ) (h : ∀ a ∈ ls,a<n) : powSum ls < 2^n := by
  have he : powSum ls = foldMask ls := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hb := (powSum_bits ls hn i).trans (foldBits ls i).symm
    cases eq₁ : (powSum ls).testBit i <;> cases eq₂ : (foldMask ls).testBit i <;>
      simp_all
  rw [he]
  exact foldMask_lt ls n h

end BitFaces
#print axioms BitFaces.decode_encode
#print axioms BitFaces.bounded_eq_of_decode
#print axioms BitFaces.erase
#print axioms BitFaces.submask_iff
#print axioms BitFaces.powSum_bits
