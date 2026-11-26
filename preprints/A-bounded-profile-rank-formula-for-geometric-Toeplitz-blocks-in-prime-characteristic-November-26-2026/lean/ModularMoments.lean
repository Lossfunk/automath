import HassePowers
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Div

open Polynomial Finset ToeplitzResidues
open scoped Polynomial BigOperators
namespace ModularToeplitz
variable {F : Type*} [Field F]

lemma hasse_lift_monomial (a : F) (t j : ℕ) :
    X^j * hasseDeriv j (monomial t a) = monomial t ((t.choose j : F)*a) := by
  rw [hasseDeriv_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  by_cases h : j ≤ t
  · rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le h]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

lemma hasse_lift_unfolded {I : Type*} (S : Finset I) (t : I → ℕ) (v : I → F) (j : ℕ) :
    X^j * hasseDeriv j (unfolded S t v) =
      unfolded S t (fun i => (Nat.choose (t i) j : F)*v i) := by
  rw [unfolded, map_sum, mul_sum, unfolded]
  exact Finset.sum_congr rfl (fun i _ => hasse_lift_monomial _ _ _)

lemma geom_eval_one (e : ℕ) : (geom e : F[X]).eval 1 = (e : F) := by
  simp [geom,eval_geom_sum]

lemma geom_coprime_X_sub_one {e : ℕ} (hn : (e : F) ≠ 0) :
    IsCoprime (geom e : F[X]) (X-1) := by
  have hm : (X-1 : F[X]) ∣ geom e - C (e : F) := by
    rw [show (X-1 : F[X]) = X-C 1 by simp, dvd_iff_isRoot]
    simp [IsRoot, geom_eval_one]
  obtain ⟨q,hq⟩ := hm
  refine ⟨C (e : F)⁻¹, -(C (e : F)⁻¹*q), ?_⟩
  calc
    _ = C (e : F)⁻¹ * (geom e - (X-1)*q) := by ring
    _ = C (e : F)⁻¹ * C (e : F) := by rw [← hq]; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hn, C_1]

lemma geometric_wild_factor {p : ℕ} [Fact p.Prime] [CharP F p] (e a : ℕ) :
    (geom (e*p^a) : F[X]) = (geom e)^ (p^a) * (X-1)^(p^a-1) := by
  have hp : 0 < p^a := pow_pos (Fact.out : p.Prime).pos _
  have hx : (X-1 : F[X]) ≠ 0 := by
    simpa using (X_sub_C_ne_zero (1 : F))
  apply mul_right_cancel₀ hx
  rw [geom_mul]
  calc
    (X : F[X])^(e*p^a)-1 = (X^e-1)^(p^a) := by
      rw [sub_pow_char_pow, one_pow, pow_mul]
    _ = (geom e)^ (p^a) * (X-1)^(p^a-1) * (X-1) := by
      rw [← geom_mul, mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]

lemma weightedHasseAtOne {I : Type*} (S : Finset I) (t : I → ℕ) (v : I → F) (j : ℕ) :
    (hasseDeriv j (unfolded S t v)).eval 1 = ∑ i ∈ S, (Nat.choose (t i) j : F)*v i := by
  have h := congrArg (Polynomial.eval (1 : F)) (hasse_lift_unfolded S t v j)
  simpa [unfolded,eval_mul,eval_pow,eval_X,eval_finset_sum,eval_monomial] using h

lemma sum_residue {I : Type*} (S : Finset I) (t : I → ℕ) (v : I → F) {e : ℕ} (he : 0<e) :
    (∑ r ∈ range e, residueSum S t v e r) = ∑ i ∈ S, v i := by
  classical
  simp only [residueSum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (t i % e)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact (h (mem_range.mpr (Nat.mod_lt _ he))).elim

/-- The first stage works over the input field, with no splitting field. -/
theorem geometric_power_dvd_iff_modular_moments {I : Type*} {p : ℕ}
    [Fact p.Prime] [CharP F p] (S : Finset I) (t : I → ℕ) (v : I → F)
    (e a L : ℕ) (he : 0<e) (hn : (e : F) ≠ 0) :
    (geom (e*p^a))^L ∣ unfolded S t v ↔
      ∀ j < L*p^a, ∃ g : F, (∀ r < e,
        residueSum S t (fun i => (Nat.choose (t i) j : F)*v i) e r = g) ∧
        (j < L*(p^a-1) → g=0) := by
  let V := unfolded S t v
  have hcop : IsCoprime ((geom e : F[X])^(L*p^a)) ((X-1)^(L*(p^a-1))) :=
    (geom_coprime_X_sub_one hn).pow
  have hd : (geom (e*p^a) : F[X])^L = (geom e)^(L*p^a)*(X-1)^(L*(p^a-1)) := by
    rw [geometric_wild_factor, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (p^a) L,
      Nat.mul_comm (p^a-1) L]
  have hB : IsCoprime (X-1 : F[X]) (derivative (X-1)) := by
    refine ⟨0,1,?_⟩
    simp
  have hA (j : ℕ) : geom e ∣ hasseDeriv j V ↔ ∃ g : F, ∀ r < e,
        residueSum S t (fun i => (Nat.choose (t i) j : F)*v i) e r = g := by
    have hg := geometric_dvd_mul_X_pow_iff (F:=F) he j (hasseDeriv j V)
    rw [← hg]
    change geom e ∣ X^j * hasseDeriv j (unfolded S t v) ↔ _
    rw [hasse_lift_unfolded, geometric_dvd_iff_residue_sums _ _ _ e he]
  have hJ (j : ℕ) (g : F) (hg : ∀ r < e,
        residueSum S t (fun i => (Nat.choose (t i) j : F)*v i) e r = g) :
      (X-1 : F[X]) ∣ hasseDeriv j V ↔ g=0 := by
    rw [show (X-1 : F[X]) = X-C 1 by simp, dvd_iff_isRoot]
    change (hasseDeriv j (unfolded S t v)).eval 1 = 0 ↔ _
    rw [weightedHasseAtOne, ← sum_residue _ _ _ he]
    have hs : (∑ r ∈ range e, residueSum S t (fun i => (Nat.choose (t i) j : F)*v i) e r) =
        (e : F)*g := by
      rw [Finset.sum_congr rfl (fun r hr => hg r (mem_range.mp hr))]
      simp [nsmul_eq_mul]
    rw [hs]
    simp [hn]
  have hk : L*(p^a-1) ≤ L*p^a := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [hd]
  change _ ∣ V ↔ _
  constructor
  · intro h j hj
    have ha := (power_dvd_iff_hasse (geometricBezout he hn) _).mp
      ((dvd_mul_right _ _).trans h)
    have hb := (power_dvd_iff_hasse (show ∃ a b, _ from hB) _).mp
      ((dvd_mul_left _ _).trans h)
    obtain ⟨g,hg⟩ := (hA j).mp (ha j hj)
    exact ⟨g,hg,fun hj' => (hJ j g hg).mp (hb j hj')⟩
  · intro h
    apply hcop.mul_dvd
    · apply (power_dvd_iff_hasse (geometricBezout he hn) _).mpr
      intro j hj
      obtain ⟨g,hg,_⟩ := h j hj
      exact (hA j).mpr ⟨g,hg⟩
    · apply (power_dvd_iff_hasse (show ∃ a b, _ from hB) _).mpr
      intro j hj
      obtain ⟨g,hg,hg0⟩ := h j (lt_of_lt_of_le hj hk)
      exact (hJ j g hg).mpr (hg0 hj)

#print axioms geometric_power_dvd_iff_modular_moments
end ModularToeplitz
