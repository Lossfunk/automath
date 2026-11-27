import PrimeCert
import PhysicalReplay
import Centered
import Mathlib.Tactic.NormNum

namespace Catalytic
open scoped BigOperators

def countNat {t I : Type*} [Fintype t] [DecidableEq I] (x : t → I) (i : I) : ℕ :=
  (Finset.univ.filter (fun j => x j=i)).card

def frequencyNat {t I : Type*} [Fintype t] [Fintype I] [DecidableEq I] (x : t → I) : ℕ :=
  ∑ i, (countNat x i)^2

theorem count_as_sum {t I : Type*} [Fintype t] [DecidableEq I] (x : t → I) (i : I) :
    countNat x i = ∑ j, if x j=i then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [countNat]

theorem frequency_cast {F t I : Type*} [Field F] [Fintype t] [Fintype I] [DecidableEq I]
    (x : t → I) : (frequencyNat x : F) = squareFrequency x := by
  unfold frequencyNat squareFrequency
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_pow,count_as_sum,Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : x j=i <;> simp [hj]

theorem frequency_bound {t I : Type*} [Fintype t] [Fintype I] [DecidableEq I]
    (x : t → I) : frequencyNat x ≤ (Fintype.card t)^2 := by
  have he : (∑ i, countNat x i)=Fintype.card t := by
    simp_rw [count_as_sum]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq,Finset.mem_univ]
  calc
    _ ≤ ∑ i, Fintype.card t * countNat x i := by
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact Nat.mul_le_mul_right _
        (Finset.card_le_univ (Finset.univ.filter (fun j => x j=i)))
    _ = _ := by rw [← Finset.mul_sum, he, pow_two]

local instance : Fact (Nat.Prime replayPrime) := ⟨replay_prime_certificate⟩

theorem two_ne_replay : (2 : ZMod replayPrime) ≠ 0 := by decide

theorem sparse_physical_exact_integer (x : Time 15 → PairSymbol 512)
    (mem : Fin 512 → Bank (ZMod replayPrime) 15) :
    (((65536 : ℕ) : ZMod replayPrime) +
      2 * physicalOutput (splitA replayRoot oneHot) (splitB replayRoot oneHot) x mem).val =
      frequencyNat x := by
  have H := physical_oneHot_exact replayRoot replay_root_square two_ne_replay x mem
  change ((65536 : ℕ) : ZMod replayPrime) + 2 * _ = _ at H
  rw [H, ← frequency_cast, ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have h := frequency_bound x
  have hl : (Fintype.card (Time 15))^2 < replayPrime := by
    simp only [Time,Fintype.card_fin]
    decide
  exact h.trans_lt hl

theorem sparse_physical_restores (x : Time 15 → PairSymbol 512)
    (mem : Fin 512 → Bank (ZMod replayPrime) 15) :
    physicalFold (splitB replayRoot oneHot) (-1) x (fun _ => true) (List.finRange _)
      (physicalFold (splitB replayRoot oneHot) 1 x (fun _ => true) (List.finRange _) mem) = mem :=
  physical_tape_restoration _ (fun a q h => (oneHot_sparse replayRoot a q h).2) x mem

theorem register_comparison :
    512 * 2^15 = 16777216 ∧ 1024 * (65536-1) = 67107840 ∧
    1000 * (16777216-16760832) < 16760832 ∧
    3*(15+1)=48 := by decide

def offset1088 : ZMod replayPrime := 3677170990

theorem offset1088_ok : 2*offset1088+(Fintype.card (PairSymbol 544) : ZMod replayPrime)*offset1088^2=1 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  decide

theorem centered_optimal_upper (dirty : Fin (544*32768) → ZMod replayPrime)
    (x : Fin (2*32768) → Option (PairSymbol 544)) :
    (((65536 : ℕ) : ZMod replayPrime) +
      2 * (immediateReplay (splitA replayRoot (centerVec offset1088))
        (splitB replayRoot (centerVec offset1088)) dirty x + correction x)).val =
        frequencyNat x := by
  have H := centered_exact replayRoot replay_root_square two_ne_replay offset1088
    offset1088_ok dirty x
  change ((65536 : ℕ) : ZMod replayPrime)+2*_= _ at H
  rw [H, ← frequency_cast, ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have h := frequency_bound x
  have hl : (Fintype.card (Fin (2*32768)))^2 < replayPrime := by
    simp only [Fintype.card_fin]
    decide
  exact h.trans_lt hl

theorem centered_optimal_lower (d : ℕ)
    (U R L M : Fin 65536 → Option (Fin 1088) → Fin d → ZMod replayPrime)
    (c : Fin 65536 → Option (Fin 1088) → ZMod replayPrime)
    (hrestore : ∀ x r, wholeRegister U x r + wholeRegister R x r = 0)
    (h : ∀ (initial : Fin d → ZMod replayPrime) (x : Fin 65536 → Option (Fin 1088)),
      (65536 : ZMod replayPrime) + 2*generalReplay U R L M c initial x = squareFrequency x) :
    17825792 ≤ d := by
  have hdim := generalReplay_register_lower two_ne_replay
    (by decide : ((1088 : ℕ) : ZMod replayPrime)+1 ≠ 0) U R L M c hrestore h
  omega

theorem centered_register_count : 544*32768=17825792 ∧
    Fintype.card (Option (PairSymbol 544))=1089 := by
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  decide

#print axioms sparse_physical_exact_integer
#print axioms sparse_physical_restores
#print axioms register_comparison
#print axioms centered_optimal_upper
#print axioms centered_optimal_lower
end Catalytic
