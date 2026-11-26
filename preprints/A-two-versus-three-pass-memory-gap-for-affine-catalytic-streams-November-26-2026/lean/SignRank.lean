import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Catalytic
open scoped BigOperators

variable {F : Type*} [Field F]

def sign {p : ℕ} (i j : Fin p) : F := if i ≤ j then 1 else -1

theorem sign_next_sub {p : ℕ} (i : Fin p) (hi : i.val + 1 < p) (j : Fin p) :
    sign (F := F) i j - sign ⟨i.val + 1, hi⟩ j = if i = j then 2 else 0 := by
  by_cases h : i = j
  · subst j
    have hn : ¬ (⟨i.val + 1, hi⟩ : Fin p) ≤ i := by
      change ¬ i.val + 1 ≤ i.val
      omega
    simp [sign, hn]
    ring
  · have hval : i.val ≠ j.val := fun e => h (Fin.ext e)
    have he : i ≤ j ↔ (⟨i.val + 1, hi⟩ : Fin p) ≤ j := by
      change i.val ≤ j.val ↔ i.val + 1 ≤ j.val
      omega
    simp [sign, h, he]

theorem sign_kernel_eq_zero {p : ℕ}
    (h₂ : (2 : F) ≠ 0) (x : Fin p → F)
    (hx : ∀ i, ∑ j, sign i j * x j = 0) : x = 0 := by
  have body : ∀ i : Fin p, i.val + 1 < p → x i = 0 := by
    intro i hi
    have h := sub_eq_zero.mpr ((hx i).trans (hx ⟨i.val + 1, hi⟩).symm)
    rw [← Finset.sum_sub_distrib] at h
    simp_rw [← sub_mul, sign_next_sub i hi] at h
    simp [ite_mul, h₂] at h
    exact h
  funext i
  change x i = 0
  by_cases hi : i.val + 1 < p
  · exact body i hi
  · have h := hx i
    have hre : (∑ j, sign i j * x j) = x i := by
      rw [Finset.sum_eq_single i]
      · simp [sign]
      · intro j _ hj
        have hne : j.val ≠ i.val := fun e => hj (Fin.ext e)
        rw [body j (by have := j.isLt; omega), mul_zero]
      · simp
    rwa [hre] at h

end Catalytic

namespace Catalytic
open scoped BigOperators
variable {F : Type*} [Field F]

def contrast {k : ℕ} (a b : Fin k) : F := if a = b then 2 else 1

theorem contrast_kernel_eq_zero {k : ℕ}
    (hk : ((k : F) + 1) ≠ 0) (x : Fin k → F)
    (hx : ∀ a, ∑ b, contrast a b * x b = 0) : x = 0 := by
  have he : ∀ a, x a = -(∑ b, x b) := by
    intro a
    have hid : ∑ b, contrast a b * x b = x a + ∑ b, x b := by
      unfold contrast
      have he' (b : Fin k) : (if a = b then (2 : F) else 1) * x b =
          (if a = b then x b else 0) + x b := by
        split_ifs <;> ring
      simp_rw [he', Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq]
    have hxa := hx a
    rw [hid] at hxa
    exact eq_neg_of_add_eq_zero_left hxa
  have hsum : (∑ b, x b) = -((k : F) * (∑ b, x b)) := by
    conv_lhs => arg 2; ext b; rw [he b]
    simp
  have hc : ((k : F) + 1) * (∑ b, x b) = 0 := by
    linear_combination hsum
  have hz := (mul_eq_zero.mp hc).resolve_left hk
  funext a
  simpa [hz] using he a

theorem block_kernel_eq_zero {p k : ℕ} (h₂ : (2 : F) ≠ 0)
    (hk : ((k : F) + 1) ≠ 0) (x : Fin p → Fin k → F)
    (hx : ∀ (i : Fin p) (a : Fin k),
      ∑ j, sign i j * (∑ b, contrast a b * x j b) = 0) : x = 0 := by
  funext j
  apply contrast_kernel_eq_zero hk
  intro a
  have hs := sign_kernel_eq_zero h₂ (fun j => ∑ b, contrast a b * x j b)
    (fun i => hx i a)
  exact congrFun hs j

#print axioms block_kernel_eq_zero
end Catalytic

namespace Catalytic
open scoped BigOperators
variable {F : Type*} [Field F]

def expand {p k d : ℕ} (U : Fin p → Fin k → Fin d → F) :
    (Fin p → Fin k → F) →ₗ[F] (Fin d → F) where
  toFun x c := ∑ j, ∑ b, x j b * U j b c
  map_add' x y := by
    funext c
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    funext c
    simp [mul_assoc, Finset.mul_sum]

theorem block_rank_lower {p k d : ℕ} (h₂ : (2 : F) ≠ 0)
    (hk : ((k : F) + 1) ≠ 0) (V U : Fin p → Fin k → Fin d → F)
    (hVU : ∀ i j a b, (∑ c, V i a c * U j b c) = sign i j * contrast a b) :
    p * k ≤ d := by
  have hker (x : Fin p → Fin k → F) (hx : expand U x = 0) : x = 0 := by
    apply block_kernel_eq_zero h₂ hk x
    intro i a
    have hid :
        (∑ c, V i a c * expand U x c) =
          ∑ j, sign i j * (∑ b, contrast a b * x j b) := by
      simp only [expand, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      calc
        (∑ c, V i a c * (x j b * U j b c)) =
            ∑ c, (V i a c * U j b c) * x j b := by
          apply Finset.sum_congr rfl
          intro c _
          ring
        _ = (∑ c, V i a c * U j b c) * x j b := by rw [Finset.sum_mul]
        _ = sign i j * (contrast a b * x j b) := by rw [hVU, mul_assoc]
    rw [hx] at hid
    simpa using hid.symm
  have hinj : Function.Injective (expand U) := by
    intro x y h
    have hs : expand U (x-y) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hker _ hs)
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi_fintype] using hdim

#print axioms block_rank_lower
end Catalytic

namespace Catalytic

open scoped BigOperators
variable {F : Type*} [Field F]

def alter {t : Type*} [DecidableEq t] {A : Type*}
    (s u : t) (a b z : A) (i : t) : A :=
  if i = s then a else if i = u then b else z

def mix {A : Type*} (H : A → A → F) (a b z : A) : F :=
  H a b - H a z - H z b + H z z

theorem mix_double_sum {t A : Type*} [Fintype t] [DecidableEq t]
    (D : t → t → A → A → F) (s u : t) (hsu : s ≠ u) (a b z : A)
    (hdiag : ∀ i x y, D i i x y = 0)
    (hrev : ∀ x y, D u s x y = 0) :
    mix (fun c d => ∑ i, ∑ j,
      D i j (alter s u c d z i) (alter s u c d z j)) a b z =
      mix (D s u) a b z := by
  unfold mix
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single u]
    · simp [alter, hsu, Ne.symm hsu]
    · intro j _ hju
      by_cases hjs : j = s
      · subst j
        simp [hdiag]
      · simp [alter, hju, hjs]
    · simp
  · intro i _ his
    apply Finset.sum_eq_zero
    intro j _
    by_cases hiu : i = u
    · subst i
      by_cases hjs : j = s
      · subst j
        simp [hrev]
      · simp [alter, Ne.symm hsu, hjs]
    · by_cases hjs : j = s <;> simp [alter, his, hiu, hjs]
  · simp

theorem mix_sum_unary {t A : Type*} [Fintype t] [DecidableEq t]
    (D : t → A → F) (s u : t) (a b z : A) :
    mix (fun c d => ∑ i, D i (alter s u c d z i)) a b z = 0 := by
  unfold mix
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  unfold alter
  split_ifs <;> ring

#print axioms mix_double_sum
end Catalytic

namespace Catalytic
open scoped BigOperators

variable {F : Type*} [Field F]

def orderedPairs {t A : Type*} [Fintype t] [LinearOrder t]
    (C : t → t → A → A → F) (x : t → A) : F :=
  ∑ i, ∑ j, if i < j then C i j (x i) (x j) else 0

theorem mix_orders {t A : Type*} [Fintype t] [LinearOrder t]
    (C : t → t → A → A → F) {s u : t} (hsu : s < u) (a b z : A) :
    mix (fun c d => orderedPairs C (alter s u c d z)) a b z =
      mix (C s u) a b z := by
  let D i j (x y : A) := if i < j then C i j x y else 0
  simpa only [orderedPairs, D, if_pos hsu] using
    (mix_double_sum D s u (ne_of_lt hsu) a b z
      (by simp [D]) (by simp [D, not_lt_of_ge hsu.le]))

def sympl {d : ℕ} (U L V M : Fin d → F) : F :=
  ∑ r, (U r * M r - V r * L r)

theorem sympl_swap {d} (U L V M : Fin d → F) :
    sympl U L V M = -sympl V M U L := by
  rw [sympl, sympl, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

def symplOp {t A : Type*} {d : ℕ} (U L : t → A → Fin d → F)
    (s u : t) (a b : A) := sympl (U s a) (L s a) (U u b) (L u b)

theorem mix_symplOp {t A : Type*} {d : ℕ} (U L : t → A → Fin d → F)
    (s u : t) (a b z : A) :
    mix (symplOp U L s u) a b z =
      sympl (U s a - U s z) (L s a - L s z) (U u b - U u z) (L u b - L u z) := by
  simp only [symplOp, mix, sympl, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Pi.sub_apply]
  ring

def equalPair {t A : Type*} [DecidableEq A] (_ _ : t) (a b : A) : F :=
  if a = b then 1 else 0

theorem mix_equalPair {t : Type*} {k : ℕ} (s u : t) (a b : Fin k) :
    mix (equalPair (F := F) s u) (some a) (some b) none = contrast a b := by
  by_cases he : a = b
  · simp [mix, equalPair, contrast, he]
    ring
  · simp [mix, equalPair, contrast, he]

theorem pair_measurement {t : Type*} [Fintype t] [LinearOrder t] {k d : ℕ}
    (U L : t → Option (Fin k) → Fin d → F) (unary : t → Option (Fin k) → F)
    (h : ∀ x : t → Option (Fin k),
      (∑ i, unary i (x i)) + orderedPairs (symplOp U L) x = orderedPairs equalPair x)
    {s u : t} (hsu : s < u) (a b : Fin k) :
    sympl (U s (some a) - U s none) (L s (some a) - L s none)
      (U u (some b) - U u none) (L u (some b) - L u none) = contrast a b := by
  have hh : mix (fun c d =>
      (∑ i, unary i (alter s u c d none i)) +
       orderedPairs (symplOp U L) (alter s u c d none)) (some a) (some b) none =
      mix (fun c d => orderedPairs equalPair (alter s u c d none)) (some a) (some b) none := by
    simp_rw [h]
  have hadd (f g : Option (Fin k) → Option (Fin k) → F) :
      mix (fun c d => f c d + g c d) (some a) (some b) none =
      mix f (some a) (some b) none + mix g (some a) (some b) none := by
    unfold mix
    ring
  rw [hadd, mix_sum_unary, zero_add, mix_orders _ hsu, mix_orders _ hsu,
      mix_symplOp, mix_equalPair] at hh
  exact hh

#print axioms pair_measurement
end Catalytic

namespace Catalytic
open scoped BigOperators
variable {F : Type*} [Field F]

def join {d : ℕ} (x y : Fin d → F) : Fin (d+d) → F := Fin.addCases x y

theorem dot_join {d : ℕ} (U L V M : Fin d → F) :
    (∑ r, join U (-L) r * join M V r) = sympl U L V M := by
  rw [Fin.sum_univ_add]
  simp only [join, Fin.addCases_left, Fin.addCases_right, Pi.neg_apply, neg_mul,
    sympl, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp only [mul_comm]

theorem evenOdd_affine_lower {m k d : ℕ}
    (h₂ : (2 : F) ≠ 0) (hk : ((k : F) + 1) ≠ 0)
    (U L : Fin m → Option (Fin k) → Fin d → F) (unary : Fin m → Option (Fin k) → F)
    (h : ∀ x : Fin m → Option (Fin k),
      (∑ i, unary i (x i)) + orderedPairs (symplOp U L) x = orderedPairs equalPair x) :
    (m / 2) * k ≤ 2*d := by
  let p := m / 2
  let ev (i : Fin p) : Fin m := ⟨2*i.val, by have := i.isLt; dsimp [p] at this; omega⟩
  let od (j : Fin p) : Fin m := ⟨2*j.val+1, by have := j.isLt; dsimp [p] at this; omega⟩
  let du (t : Fin m) (a : Fin k) := U t (some a) - U t none
  let dl (t : Fin m) (a : Fin k) := L t (some a) - L t none
  have hdim := block_rank_lower h₂ hk
    (fun i a => join (du (ev i) a) (-dl (ev i) a))
    (fun j b => join (dl (od j) b) (du (od j) b)) ?_
  · simpa [p, two_mul] using hdim
  · intro i j a b
    rw [dot_join]
    by_cases hij : i ≤ j
    · have hh : ev i < od j := by
        change 2*i.val < 2*j.val+1
        change i.val ≤ j.val at hij
        omega
      simpa [sign, hij, du, dl] using pair_measurement U L unary h hh a b
    · have hh : od j < ev i := by
        change 2*j.val+1 < 2*i.val
        change ¬ i.val ≤ j.val at hij
        omega
      rw [sympl_swap]
      have hm := pair_measurement U L unary h hh b a
      have hs : contrast (F := F) b a = contrast a b := by
        simp [contrast, eq_comm]
      simp [sign, hij, du, dl, hm, hs]

#print axioms evenOdd_affine_lower
end Catalytic

namespace Catalytic
open scoped BigOperators
variable {F : Type*} [Field F]

def prefixRegister {t A : Type*} [Fintype t] [LinearOrder t] {d : ℕ}
    (U : t → A → Fin d → F) (x : t → A) (i : t) (r : Fin d) : F :=
  ∑ j, if j < i then U j (x j) r else 0

def wholeRegister {t A : Type*} [Fintype t] {d : ℕ}
    (U : t → A → Fin d → F) (x : t → A) (r : Fin d) : F :=
  ∑ j, U j (x j) r

def replayOutput {t A : Type*} [Fintype t] [LinearOrder t] {d : ℕ}
    (U L : t → A → Fin d → F) (c : t → A → F)
    (initial : Fin d → F) (x : t → A) : F :=
  (∑ i, c i (x i)) +
    (∑ i, ∑ r, L i (x i) r * (initial r + prefixRegister U x i r)) -
    (∑ i, ∑ r, L i (x i) r *
      (initial r + wholeRegister U x r - prefixRegister U x i r))

theorem prefix_delta {t A : Type*} [Fintype t] [LinearOrder t] {d : ℕ}
    (U : t → A → Fin d → F) (x : t → A) (i : t) (r : Fin d) :
    prefixRegister U x i r - (wholeRegister U x r - prefixRegister U x i r) =
      ∑ j, ((if j < i then U j (x j) r else 0) -
        (if i < j then U j (x j) r else 0) -
        (if i = j then U j (x j) r else 0)) := by
  unfold prefixRegister wholeRegister
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with h | h | h
  · simp [h, ne_of_gt h, not_lt_of_ge h.le]
  · subst j
    simp
  · simp [h, ne_of_lt h, not_lt_of_ge h.le]

theorem replay_identity {t A : Type*} [Fintype t] [LinearOrder t] {d : ℕ}
    (U L : t → A → Fin d → F) (c : t → A → F)
    (initial : Fin d → F) (x : t → A) :
    replayOutput U L c initial x =
      (∑ i, (c i (x i) - ∑ r, L i (x i) r * U i (x i) r)) +
        orderedPairs (symplOp U L) x := by
  have step (i : t) (r : Fin d) :
      L i (x i) r * (initial r + prefixRegister U x i r) -
      L i (x i) r *
        (initial r + wholeRegister U x r - prefixRegister U x i r) =
      ∑ j, ((if j < i then L i (x i) r * U j (x j) r else 0) -
        (if i < j then L i (x i) r * U j (x j) r else 0)) -
        L i (x i) r * U i (x i) r := by
    rw [← mul_sub]
    have he : initial r + prefixRegister U x i r -
        (initial r + wholeRegister U x r - prefixRegister U x i r) =
        prefixRegister U x i r - (wholeRegister U x r - prefixRegister U x i r) := by ring
    rw [he, prefix_delta, Finset.mul_sum]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq]
  unfold replayOutput
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, step, Finset.sum_sub_distrib]
  have swap :
      (∑ i, ∑ r, ∑ j, if j < i then L i (x i) r * U j (x j) r else 0) =
      ∑ i, ∑ r, ∑ j, if i < j then U i (x i) r * L j (x j) r else 0 := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_comm]
  rw [swap]
  have hp : orderedPairs (symplOp U L) x =
      (∑ i, ∑ r, ∑ j, if i < j then U i (x i) r * L j (x j) r else 0) -
      (∑ i, ∑ r, ∑ j, if i < j then L i (x i) r * U j (x j) r else 0) := by
    unfold orderedPairs symplOp sympl
    simp only [Finset.sum_sub_distrib, ← Finset.sum_ite_irrel]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [mul_comm]
  rw [hp]
  ring

#print axioms replay_identity
end Catalytic

namespace Catalytic
open scoped BigOperators
variable {F : Type*} [Field F]

def squareFrequency {t A : Type*} [Fintype t] [Fintype A] [DecidableEq A]
    (x : t → A) : F :=
  ∑ a : A, (∑ i : t, if x i = a then (1 : F) else 0)^2

theorem squareFrequency_pairs {t A : Type*} [Fintype t] [Fintype A] [LinearOrder t]
    [DecidableEq A] (x : t → A) :
    squareFrequency (F := F) x = (Fintype.card t : F) + 2 * orderedPairs equalPair x := by
  have he (a b : A) : (∑ c : A,
      (if a = c then (1 : F) else 0) * (if b = c then (1 : F) else 0)) =
      if a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases hh : a = b <;> simp [hh, eq_comm]
    · intro c _ hh
      simp [Ne.symm hh]
    · simp
  have hdouble : squareFrequency (F := F) x =
      ∑ i : t, ∑ j : t, equalPair i j (x i) (x j) := by
    simp only [squareFrequency, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [equalPair, eq_comm] using he (x j) (x i)
  have flip :
      (∑ i : t, ∑ j : t, if j < i then equalPair (F := F) i j (x i) (x j) else 0) =
      orderedPairs equalPair x := by
    rw [Finset.sum_comm]
    unfold orderedPairs
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [equalPair, eq_comm]
  have part (i j : t) : equalPair (F := F) i j (x i) (x j) =
      (if i = j then 1 else 0) +
      (if i < j then equalPair i j (x i) (x j) else 0) +
      (if j < i then equalPair i j (x i) (x j) else 0) := by
    rcases lt_trichotomy i j with hh | hh | hh
    · simp [hh, ne_of_lt hh, not_lt_of_ge hh.le]
    · subst j
      simp [equalPair]
    · simp [hh, ne_of_gt hh, not_lt_of_ge hh.le]
  rw [hdouble]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [part i j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [flip]
  simp [orderedPairs, two_mul, add_assoc]

theorem replay_exact_F2_catalytic_register_lower {m k d : ℕ}
    (h₂ : (2 : F) ≠ 0) (hk : ((k : F) + 1) ≠ 0)
    (U L : Fin m → Option (Fin k) → Fin d → F)
    (c : Fin m → Option (Fin k) → F) (initial : Fin d → F)
    (h : ∀ x : Fin m → Option (Fin k),
      (m : F) + 2 * replayOutput U L c initial x = squareFrequency x) :
    (m/2) * k ≤ 2*d := by
  apply evenOdd_affine_lower h₂ hk U L (fun i a => c i a - ∑ r, L i a r * U i a r)
  intro x
  have hw := h x
  rw [squareFrequency_pairs, Fintype.card_fin] at hw
  rw [← replay_identity _ _ _ initial]
  exact mul_left_cancel₀ h₂ (add_left_cancel hw)

#print axioms replay_exact_F2_catalytic_register_lower
end Catalytic

namespace Catalytic
open scoped BigOperators
variable {F : Type*} [Field F]

theorem all_inputs_sum_constant {t A : Type*} [Fintype t] [DecidableEq t]
    (g : t → A → F) (h : ∀ x : t → A, ∑ i, g i (x i) = 0)
    (i : t) (a z : A) : g i a = g i z := by
  have hp := h (fun j => if j = i then a else z)
  have hb := h (fun _ => z)
  have hs := sub_eq_zero.mpr (hp.trans hb.symm)
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] at hs
  · apply sub_eq_zero.mp
    simpa using hs
  · intro j _ hji
    simp [hji]
  · simp

def generalReplay {t A : Type*} [Fintype t] [LinearOrder t] {d : ℕ}
    (U R L M : t → A → Fin d → F) (c : t → A → F)
    (initial : Fin d → F) (x : t → A) : F :=
  (∑ i, c i (x i)) +
    (∑ i, ∑ r, L i (x i) r * (initial r + prefixRegister U x i r)) +
    (∑ i, ∑ r, M i (x i) r *
      (initial r + wholeRegister U x r + prefixRegister R x i r))

theorem generalReplay_register_lower {m k d : ℕ}
    (h₂ : (2 : F) ≠ 0) (hk : ((k : F) + 1) ≠ 0)
    (U R L M : Fin m → Option (Fin k) → Fin d → F)
    (c : Fin m → Option (Fin k) → F)
    (hrestore : ∀ x r, wholeRegister U x r + wholeRegister R x r = 0)
    (h : ∀ (initial : Fin d → F) (x : Fin m → Option (Fin k)),
      (m : F) + 2 * generalReplay U R L M c initial x = squareFrequency x) :
    (m/2) * k ≤ 2*d := by
  have hjunk (x : Fin m → Option (Fin k)) (r : Fin d) :
      ∑ i, (L i (x i) r + M i (x i) r) = 0 := by
    let e : Fin d → F := fun q => if q = r then 1 else 0
    have he := mul_left_cancel₀ h₂ (add_left_cancel ((h e x).trans (h 0 x).symm))
    have hp : generalReplay U R L M c e x - generalReplay U R L M c 0 x =
        ∑ i, (L i (x i) r + M i (x i) r) := by
      unfold generalReplay
      simp only [Pi.zero_apply, zero_add, mul_add, Finset.sum_add_distrib]
      have hr : ∀ (V : Fin m → Option (Fin k) → Fin d → F) (i : Fin m),
          (∑ q, V i (x i) q * e q) = V i (x i) r := by
        intro V i
        simp [e, mul_ite, Finset.sum_ite_eq']
      simp only [hr]
      ring
    rw [he, sub_self] at hp
    exact hp.symm
  let g (i : Fin m) (r : Fin d) := U i none r + R i none r
  let b (i : Fin m) (r : Fin d) := L i none r + M i none r
  have hR (i : Fin m) (a : Option (Fin k)) (r : Fin d) :
      R i a r = g i r - U i a r := by
    have hg : ∀ x : Fin m → Option (Fin k), ∑ j, (U j (x j) r + R j (x j) r) = 0 := by
      intro x
      rw [Finset.sum_add_distrib]
      exact hrestore x r
    have he := all_inputs_sum_constant (fun j x => U j x r + R j x r) hg i a none
    dsimp [g]
    linear_combination he
  have hM (i : Fin m) (a : Option (Fin k)) (r : Fin d) :
      M i a r = b i r - L i a r := by
    have he := all_inputs_sum_constant (fun j x => L j x r + M j x r) (fun x => hjunk x r) i a none
    dsimp [b]
    linear_combination he
  let gp (i : Fin m) (r : Fin d) := ∑ j : Fin m, if j < i then g j r else 0
  have hPrefix (x : Fin m → Option (Fin k)) (i : Fin m) (r : Fin d) :
      prefixRegister R x i r = gp i r - prefixRegister U x i r := by
    unfold prefixRegister gp
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hh <;> simp [hR]
  let c' (i : Fin m) (a : Option (Fin k)) := c i a +
    ∑ r, ((∑ j : Fin m, b j r) * U i a r -
       (∑ j : Fin m, if i < j then b j r else 0) * U i a r +
       (b i r - L i a r) * gp i r)
  have hConst (x : Fin m → Option (Fin k)) :
    generalReplay U R L M c 0 x = replayOutput U L c' 0 x := by
    have hBack :
      (∑ i, ∑ r, b i r * prefixRegister U x i r) =
        ∑ i, ∑ r, (∑ j : Fin m, if i < j then b j r else 0) * U i (x i) r := by
      simp only [prefixRegister, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
      exact Finset.sum_comm
    have hWhole :
      (∑ i, ∑ r, b i r * wholeRegister U x r) =
        ∑ i, ∑ r, (∑ j : Fin m, b j r) * U i (x i) r := by
      simp only [wholeRegister, Finset.mul_sum, Finset.sum_mul]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
      exact Finset.sum_comm
    unfold generalReplay replayOutput
    simp only [hM, hPrefix, Pi.zero_apply, zero_add]
    have point (i : Fin m) (r : Fin d) :
        (b i r - L i (x i) r) *
           (wholeRegister U x r + (gp i r - prefixRegister U x i r)) =
        -(L i (x i) r * (wholeRegister U x r - prefixRegister U x i r)) +
        b i r * wholeRegister U x r - b i r * prefixRegister U x i r +
        (b i r - L i (x i) r) * gp i r := by ring
    simp only [point, c', Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rw [hBack, hWhole]
    ring
  apply replay_exact_F2_catalytic_register_lower h₂ hk U L c' 0
  intro x
  rw [← hConst x]
  exact h 0 x

#print axioms generalReplay_register_lower
end Catalytic

namespace Catalytic
theorem example_register_count (d : ℕ) (h : (65536/2)*1023 ≤ 2*d) :
    16760832 ≤ d := by omega
#print axioms example_register_count
end Catalytic

namespace Catalytic
open scoped BigOperators
variable {F : Type*} [Field F]

/-- Pass 1 reads minus the selected counter and increments it; pass 2 reads
    plus the selected counter without writing; pass 3 decrements it. -/
def threePassCount {t A : Type*} [Fintype t] [LinearOrder t] [DecidableEq A]
    (initial : A → F) (x : t → A) : F :=
   (∑ i : t, (initial (x i) + ∑ j : t, equalPair (F := F) i j (x i) (x j))) -
   (∑ i : t, (initial (x i) + ∑ j : t,
      if j < i then equalPair (F := F) i j (x i) (x j) else 0)) -
   (Fintype.card t : F)

theorem three_pass_exact {t A : Type*} [Fintype t] [Fintype A] [LinearOrder t]
    [DecidableEq A] (initial : A → F) (x : t → A) :
    (Fintype.card t : F) + 2 * threePassCount initial x = squareFrequency x := by
  have gap (i j : t) : equalPair (F := F) i j (x i) (x j) -
      (if j < i then equalPair i j (x i) (x j) else 0) =
      (if i = j then 1 else 0) +
       (if i < j then equalPair i j (x i) (x j) else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · subst j
      simp [equalPair]
    · simp [h, ne_of_gt h, not_lt_of_ge h.le]
  have hg : threePassCount initial x = orderedPairs equalPair x := by
    unfold threePassCount
    simp only [← Finset.sum_sub_distrib, add_sub_add_left_eq_sub, gap,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_univ]
    simp [orderedPairs]
  rw [hg, squareFrequency_pairs]

theorem three_pass_restores {t A : Type*} [Fintype t] [DecidableEq A]
    (initial : A → F) (x : t → A) (a : A) :
    initial a + (∑ j : t, if x j = a then (1 : F) else 0) -
      (∑ j : t, if x j = a then (1 : F) else 0) = initial a := by ring

#print axioms three_pass_exact
#print axioms three_pass_restores
end Catalytic
