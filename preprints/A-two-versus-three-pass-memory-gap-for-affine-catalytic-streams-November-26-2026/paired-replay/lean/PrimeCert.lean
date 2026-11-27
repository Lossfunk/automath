import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

namespace Catalytic

def replayPrime : ℕ := 4630511617
def replayRoot : ZMod replayPrime := 2892246839

theorem replay_root_square : replayRoot^2 = -1 := by decide

theorem beta_half_order : (2162115990 : ZMod replayPrime) ^ (2^25) = -1 := by
  have e0 : (2162115990 : ZMod replayPrime) ^ (2^0) = 2162115990 := by simp
  have e1 : (2162115990 : ZMod replayPrime) ^ (2^1) = 2584848030 := by
    rw [pow_succ (2 : ℕ) 0, pow_mul, e0]
    decide
  have e2 : (2162115990 : ZMod replayPrime) ^ (2^2) = 795615964 := by
    rw [pow_succ (2 : ℕ) 1, pow_mul, e1]
    decide
  have e3 : (2162115990 : ZMod replayPrime) ^ (2^3) = 2050572551 := by
    rw [pow_succ (2 : ℕ) 2, pow_mul, e2]
    decide
  have e4 : (2162115990 : ZMod replayPrime) ^ (2^4) = 2005037476 := by
    rw [pow_succ (2 : ℕ) 3, pow_mul, e3]
    decide
  have e5 : (2162115990 : ZMod replayPrime) ^ (2^5) = 3712131139 := by
    rw [pow_succ (2 : ℕ) 4, pow_mul, e4]
    decide
  have e6 : (2162115990 : ZMod replayPrime) ^ (2^6) = 2206155433 := by
    rw [pow_succ (2 : ℕ) 5, pow_mul, e5]
    decide
  have e7 : (2162115990 : ZMod replayPrime) ^ (2^7) = 3227719618 := by
    rw [pow_succ (2 : ℕ) 6, pow_mul, e6]
    decide
  have e8 : (2162115990 : ZMod replayPrime) ^ (2^8) = 807779093 := by
    rw [pow_succ (2 : ℕ) 7, pow_mul, e7]
    decide
  have e9 : (2162115990 : ZMod replayPrime) ^ (2^9) = 342065089 := by
    rw [pow_succ (2 : ℕ) 8, pow_mul, e8]
    decide
  have e10 : (2162115990 : ZMod replayPrime) ^ (2^10) = 2038791262 := by
    rw [pow_succ (2 : ℕ) 9, pow_mul, e9]
    decide
  have e11 : (2162115990 : ZMod replayPrime) ^ (2^11) = 2627065956 := by
    rw [pow_succ (2 : ℕ) 10, pow_mul, e10]
    decide
  have e12 : (2162115990 : ZMod replayPrime) ^ (2^12) = 1786424378 := by
    rw [pow_succ (2 : ℕ) 11, pow_mul, e11]
    decide
  have e13 : (2162115990 : ZMod replayPrime) ^ (2^13) = 504479865 := by
    rw [pow_succ (2 : ℕ) 12, pow_mul, e12]
    decide
  have e14 : (2162115990 : ZMod replayPrime) ^ (2^14) = 494998470 := by
    rw [pow_succ (2 : ℕ) 13, pow_mul, e13]
    decide
  have e15 : (2162115990 : ZMod replayPrime) ^ (2^15) = 132878836 := by
    rw [pow_succ (2 : ℕ) 14, pow_mul, e14]
    decide
  have e16 : (2162115990 : ZMod replayPrime) ^ (2^16) = 619979133 := by
    rw [pow_succ (2 : ℕ) 15, pow_mul, e15]
    decide
  have e17 : (2162115990 : ZMod replayPrime) ^ (2^17) = 431413540 := by
    rw [pow_succ (2 : ℕ) 16, pow_mul, e16]
    decide
  have e18 : (2162115990 : ZMod replayPrime) ^ (2^18) = 2298002999 := by
    rw [pow_succ (2 : ℕ) 17, pow_mul, e17]
    decide
  have e19 : (2162115990 : ZMod replayPrime) ^ (2^19) = 4360763009 := by
    rw [pow_succ (2 : ℕ) 18, pow_mul, e18]
    decide
  have e20 : (2162115990 : ZMod replayPrime) ^ (2^20) = 2808772815 := by
    rw [pow_succ (2 : ℕ) 19, pow_mul, e19]
    decide
  have e21 : (2162115990 : ZMod replayPrime) ^ (2^21) = 4242646728 := by
    rw [pow_succ (2 : ℕ) 20, pow_mul, e20]
    decide
  have e22 : (2162115990 : ZMod replayPrime) ^ (2^22) = 3632591314 := by
    rw [pow_succ (2 : ℕ) 21, pow_mul, e21]
    decide
  have e23 : (2162115990 : ZMod replayPrime) ^ (2^23) = 4213282948 := by
    rw [pow_succ (2 : ℕ) 22, pow_mul, e22]
    decide
  have e24 : (2162115990 : ZMod replayPrime) ^ (2^24) = 2892246839 := by
    rw [pow_succ (2 : ℕ) 23, pow_mul, e23]
    decide
  have e25 : (2162115990 : ZMod replayPrime) ^ (2^25) = -1 := by
    rw [pow_succ (2 : ℕ) 24, pow_mul, e24]
    decide
  exact e25

theorem replay_prime_certificate : Nat.Prime replayPrime := by
  classical
  by_contra hc
  have hex : ∃ q : ℕ, Nat.Prime q ∧ q ∣ replayPrime ∧ q^2 ≤ replayPrime :=
    ⟨Nat.minFac replayPrime, Nat.minFac_prime (by decide : replayPrime ≠ 1),
      Nat.minFac_dvd _, Nat.minFac_sq_le_self (by decide : 0<replayPrime) hc⟩
  obtain ⟨q,hqp,hqd,hsq⟩ := hex
  have hq2 : q ≠ 2 := by
    intro he
    rw [he] at hqd
    exact (by decide : ¬2 ∣ replayPrime) hqd
  letI : Fact q.Prime := ⟨hqp⟩
  let f := ZMod.castHom hqd (ZMod q)
  let b := f (2162115990 : ZMod replayPrime)
  have hb : b^(2^25) = -1 := by
    have h := congrArg f beta_half_order
    simpa [b] using h
  have hn1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have he : (2 : ZMod q) = 0 := by linear_combination -h
    have hd : q ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 q).mp he
    exact hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hqp.two_le)
  have hn : b^(2^25) ≠ 1 := hb ▸ hn1
  have hfull : b^(2^26) = 1 := by rw [pow_succ (2 : ℕ) 25,pow_mul,hb]; ring
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have horder : orderOf b = 2^26 := orderOf_eq_prime_pow hn hfull
  have hbn : b ≠ 0 := by
    intro he
    simp [he] at hfull
  have dvd := ZMod.orderOf_dvd_card_sub_one hbn
  rw [horder] at dvd
  have bd := Nat.le_of_dvd (show 0<q-1 by have := hqp.two_le; omega) dvd
  have he : 2^26 ≤ q := by omega
  have H := Nat.pow_le_pow_left he 2
  have hbad : ¬((2^26)^2 ≤ replayPrime) := by decide
  exact hbad (H.trans hsq)

#print axioms replay_root_square
#print axioms replay_prime_certificate
end Catalytic
