import Doubling
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace BipartiteContracts.Model

def empty : Model 0 := ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩

def family : (n : ℕ) → Model n
  | 0 => empty
  | n+1 => (family n).step

theorem family_valid (n : ℕ) : (family n).Valid := by
  induction n with
  | zero => constructor <;> intro i <;> exact Fin.elim0 i
  | succ n ih => exact step_valid (family n) ih

def time : {n : ℕ} → (Fin n → Bool) → ℚ
  | 0, _ => 5/2
  | n+1, x => (time (fun i : Fin n => x i.succ) + if x 0 then 4 else 6)/3

def diagonal {n : ℕ} (x : Fin n → Bool) : Choice n := (x,x)

theorem time_bounds {n : ℕ} (x : Fin n → Bool) :
    2≤time x ∧ time x≤3 := by
  induction n with
  | zero => constructor <;> norm_num [time]
  | succ n ih =>
    have hi := ih (fun i : Fin n => x i.succ)
    simp only [time]
    split <;> constructor <;> linarith [hi.1,hi.2]

theorem time_open {n : ℕ} (x : Fin n → Bool) :
    2<time x ∧ time x<3 := by
  induction n with
  | zero => constructor <;> norm_num [time]
  | succ n ih =>
    have hi := ih (fun i : Fin n => x i.succ)
    simp only [time]
    split <;> constructor <;> linarith [hi.1,hi.2]

theorem fin0_unique (x y : Choice 0) : x=y := by
  apply Prod.ext <;> funext i <;> exact Fin.elim0 i

def tail {n : ℕ} (x : Fin (n+1) → Bool) : Fin n → Bool := fun i => x i.succ

theorem diagonal_eta {n : ℕ} (x : Fin (n+1) → Bool) :
    extendChoice (x 0) (x 0) (diagonal (tail x)) = diagonal x := choice_eta (diagonal x)

theorem all_diagonal_strict {n : ℕ} (x : Fin n → Bool) :
    strictWinner (family n) (time x) (diagonal x) := by
  induction n with
  | zero =>
    intro y hy
    exact False.elim (hy (fin0_unique y _))
  | succ n ih =>
    let h := tail x
    let t := time h
    have hb := time_bounds h
    have hw := ih h
    rw [← diagonal_eta x]
    by_cases hg : x 0 = true
    · have ht : time x = (t+4)/3 := by simp [time,t,h,tail,hg]; rfl
      have hte : time x ≤ 7/3 := by rw [ht]; linarith [hb.2]
      have he : 3*time x-4 = t := by rw [ht]; ring
      rw [hg]
      apply lift_early (family n) (family_valid n) hte
      rw [he]
      exact hw
    · have hg' : x 0=false := Bool.eq_false_iff.mpr hg
      have ht : time x = (t+6)/3 := by simp [time,t,h,tail,hg']; rfl
      have hte : 8/3 ≤ time x := by rw [ht]; linarith [hb.1]
      have he : 3*time x-6 = t := by rw [ht]; ring
      rw [hg']
      apply lift_late (family n) (family_valid n) hte
      rw [he]
      exact hw

theorem time_injective (n : ℕ) : Function.Injective (@time n) := by
  intro x y ht
  by_contra he
  have hn : diagonal x ≠ diagonal y := fun h => he (congrArg Prod.fst h)
  have h := all_diagonal_strict x (diagonal y) (Ne.symm hn)
  have h' := all_diagonal_strict y (diagonal x) hn
  rw [ht] at h
  exact lt_asymm h h'

def totalReward (m : Model n) : ℚ :=
  (∑ i,m.left i) + (∑ j,m.right j) + ∑ i, ∑ j,m.edge i j

theorem reward_bounds (m : Model n) (hv : m.Valid) (x : Choice n) :
    0 ≤ reward m x ∧ reward m x ≤ totalReward m := by
  have hb (v : ℚ) (hv : 0≤v) (b : Bool) : 0≤v*bit b ∧ v*bit b≤v := by
    exact ⟨mul_nonneg hv (bit_nonneg _),by simpa using mul_le_mul_of_nonneg_left (bit_le_one b) hv⟩
  unfold reward totalReward
  exact ⟨add_nonneg (add_nonneg
    (Finset.sum_nonneg fun i _ => (hb _ (hv.left i) _).1)
    (Finset.sum_nonneg fun j _ => (hb _ (hv.right j) _).1))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hb _ (hv.edge i j) _).1),
    add_le_add (add_le_add
    (Finset.sum_le_sum fun i _ => (hb _ (hv.left i) _).2)
    (Finset.sum_le_sum fun j _ => (hb _ (hv.right j) _).2))
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hb _ (hv.edge i j) _).2)⟩

def scaledReward (m : Model n) (x : Choice n) : ℚ :=
  reward m x / (1+totalReward m)

def contractPayoff (m : Model n) (α : ℚ) (x : Choice n) : ℚ :=
  α * scaledReward m x - expense m x / (1+totalReward m)

theorem scale_pos (m : Model n) (hv : m.Valid) (x : Choice n) : 0<1+totalReward m := by
  have := reward_bounds m hv x
  linarith [this.1,this.2]

theorem normalized_reward (m : Model n) (hv : m.Valid) (x : Choice n) :
    0≤scaledReward m x ∧ scaledReward m x≤1 := by
  have h := scale_pos m hv x
  obtain ⟨hl,hu⟩ := reward_bounds m hv x
  exact ⟨div_nonneg hl h.le, (div_le_iff₀ h).mpr (by linarith)⟩

theorem payoff_equiv (m : Model n) (hv : m.Valid) {t : ℚ} (ht : 0<t) (x : Choice n) :
    contractPayoff m t⁻¹ x = (t*(1+totalReward m))⁻¹ * utility m t x := by
  have hd := scale_pos m hv x
  unfold contractPayoff scaledReward utility
  field_simp
  <;> ring

/-- An explicit instance with two actions per bit realizes all 2^n prescribed
diagonal choices as unique best replies to positive linear contracts. -/
theorem exponential_strict_replies (n : ℕ) :
    (∀ z, 0≤scaledReward (family n) z ∧ scaledReward (family n) z≤1) ∧
    ∀ x : Fin n → Bool, ∃ α : ℚ, 0<α ∧ α<1 ∧
      ∀ z : Choice n, z≠diagonal x →
        contractPayoff (family n) α z < contractPayoff (family n) α (diagonal x) := by
  refine ⟨normalized_reward (family n) (family_valid n),?_⟩
  intro x
  let t := time x
  have ht : 0<t := by linarith [(time_bounds x).1]
  have htp : 1<t := by linarith [(time_bounds x).1]
  refine ⟨t⁻¹,inv_pos.mpr ht,(inv_lt_one₀ ht).mpr htp,?_⟩
  intro z hz
  rw [payoff_equiv _ (family_valid n) ht,payoff_equiv _ (family_valid n) ht]
  exact mul_lt_mul_of_pos_left (all_diagonal_strict x z hz)
    (inv_pos.mpr (mul_pos ht (scale_pos _ (family_valid n) z)))

end BipartiteContracts.Model
#print axioms BipartiteContracts.Model.exponential_strict_replies
