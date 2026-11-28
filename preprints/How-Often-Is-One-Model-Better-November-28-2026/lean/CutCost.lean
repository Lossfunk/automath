import TreeFuel

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

variable {T Y : Type*}

theorem pilot_expect_stop (P : OutcomeLaw T) (i : T) (m : ℕ)
    (a : ℕ → Y) (f : Y → ℝ) :
    (pilotTree i m fun k => .stop (a k)).expect P f =
      (pilotTree i m fun k => .stop k).expect P (fun k => f (a k)) := by
  simp only [pilot_count_law,PairTree.expect]

theorem pilot_atDepth (P : OutcomeLaw T) (i : T) (m : ℕ)
    (after : ℕ → PairTree T Y) (f : ℕ → Y → ℝ) :
    (pilotTree i m after).atDepth P f =
    (pilotTree i m fun k => .stop k).expect P (fun k =>
      (after k).atDepth P (fun n y => f (m+n) y)) := by
  induction m generalizing after f with
  | zero => simp [pilotTree,PairTree.expect]
  | succ m ih =>
    have h (n : ℕ) : m+n+1=m+1+n := by omega
    simp only [pilotTree,PairTree.atDepth,PairTree.expect,ih,h]
    refine Finset.sum_congr rfl fun o _ => congrArg (fun v => P.mass i o * v) ?_
    exact (pilot_expect_stop P i m (fun k => k+mismatch o)
      (fun k => (after k).atDepth P (fun n y => f (m+1+n) y))).symm

theorem batch_atDepth (P : OutcomeLaw T) (i : T) (m : ℕ)
    (after : ℝ → PairTree T Y) (f : ℕ → Y → ℝ) :
    (batchTree i m after).atDepth P f =
    walk (P.mass i) signed m (fun x => (after x).atDepth P (fun n y => f (m+n) y)) := by
  induction m generalizing after f with
  | zero => simp [batchTree,walk]
  | succ m ih =>
    have h (n : ℕ) : m+n+1=m+1+n := by omega
    simp only [batchTree,PairTree.atDepth,walk,ih,h]

theorem twoBatch_atDepth (P : OutcomeLaw T) (i : T) (m : ℕ)
    (after : ℝ → ℝ → PairTree T Y) (f : ℕ → Y → ℝ) :
    (twoBatchTree i m after).atDepth P f =
    walk2 P i m (fun x y => (after x y).atDepth P (fun n z => f (2*m+n) z)) := by
  induction m generalizing after f with
  | zero => simp [twoBatchTree,walk2]
  | succ m ih =>
    have h (n : ℕ) : 2*m+n+1+1=2*(m+1)+n := by omega
    simp only [twoBatchTree,PairTree.atDepth,walk2,ih,Finset.mul_sum,mul_assoc,h]

theorem rawLevel_actual_cost (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m j : ℕ)
    (f : ℕ → LevelOutput → ℝ) :
    (rawLevel i origin Δ m j).atDepth P f =
    (rawLevel i origin Δ m j).expect P (fun x => f x.2 x) := by
  cases j with
  | zero =>
    simp only [rawLevel,pilot_atDepth,pilot_count_law,batch_atDepth,batch_law,
      PairTree.expect,PairTree.atDepth,Nat.add_zero]
  | succ j =>
    simp only [rawLevel,pilot_atDepth,pilot_count_law,twoBatch_atDepth,twoBatch_law,
      PairTree.expect,PairTree.atDepth,Nat.add_zero]

namespace PairTree

theorem cut_failure_le (p : OutcomeLaw T) (t : PairTree T Y) (b : ℕ)
    (hb : 0 < b) (good : Y → Prop) :
    (t.cut b).expect p (ind (fun x => ¬ x.elim False good)) ≤
      t.expect p (ind (fun y => ¬ good y)) + t.atDepth p (fun n _ => (n:ℝ))/(b:ℝ) := by
  classical
  have hfun (x : Option Y) :
      ind (fun x => ¬ x.elim False good) x = x.elim 1 (ind (fun y => ¬ good y)) := by
    cases x <;> simp [ind]
  rw [show ind (fun x : Option Y => ¬ x.elim False good) =
      (fun x => x.elim 1 (ind (fun y => ¬ good y))) from funext hfun,cut_identity]
  rw [div_eq_mul_inv,mul_comm (t.atDepth p _),← atDepth_mul,
    ← atDepth_ignore p t (ind (fun y => ¬good y)), ← atDepth_add]
  apply atDepth_mono
  intro n y
  by_cases hn : n ≤ b
  · rw [if_pos hn]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · rw [if_neg hn]
    have h : (b:ℝ) ≤ n := by exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hn))
    have hh : 1 ≤ (b:ℝ)⁻¹ * (n:ℝ) := by
      rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hb)]
      simpa using h
    by_cases hg : good y <;> simp [ind,hg] <;> linarith

end PairTree
end PairedDiscordance
#print axioms PairedDiscordance.rawLevel_actual_cost
#print axioms PairedDiscordance.PairTree.cut_failure_le
