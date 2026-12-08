import Structure

open scoped BigOperators
open Matrix
namespace CommProbe
variable {F I : Type*} [Field F] [Fintype I]

def IsPivot (W : Submodule F (I → F)) (c : I → ℕ) (p : I) : Prop :=
  ∃ v ∈ W, v p ≠ 0 ∧ ∀ j, c j < c p → v j = 0

noncomputable def pivotRow (W : Submodule F (I → F)) (c : I → ℕ) (p : {i // IsPivot W c i}) :
    I → F := Classical.choose p.property

theorem pivot_spec (W : Submodule F (I → F)) (c : I → ℕ) (p : {i // IsPivot W c i}) :
    pivotRow W c p ∈ W ∧ pivotRow W c p p.val ≠ 0 ∧
      ∀ j, c j < c p.val → pivotRow W c p j = 0 :=
  Classical.choose_spec p.property

theorem exists_min_nonzero {J : Type*} (c : J → ℕ) (v : J → F) (hv : v ≠ 0) :
    ∃ i, v i ≠ 0 ∧ ∀ j, c j < c i → v j = 0 := by
  classical
  have he : ∃ n, ∃ i, c i = n ∧ v i ≠ 0 := by
    by_contra h
    apply hv
    ext i
    by_contra hi
    exact h ⟨c i, i, rfl, hi⟩
  obtain ⟨i, hi, hvi⟩ := Nat.find_spec he
  refine ⟨i, hvi, fun j hj => ?_⟩
  by_contra hne
  exact Nat.find_min he (hi ▸ hj) ⟨j, rfl, hne⟩

theorem pivot_span (W : Submodule F (I → F)) (c : I → ℕ)
    (hc : Function.Injective c) (N : ℕ) (hN : ∀ i, c i < N) :
    Submodule.span F (Set.range (pivotRow W c)) = W := by
  classical
  let V := Submodule.span F (Set.range (pivotRow W c))
  refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (fun p => (pivot_spec W c p).1))) ?_
  have step : ∀ m : ℕ, ∀ v ∈ W, (∀ i, c i < N - m → v i = 0) → v ∈ V := by
    intro m
    induction m with
    | zero =>
      intro v hv hz
      have hz' : v = 0 := funext fun i => hz i (by simpa using hN i)
      rw [hz']
      exact V.zero_mem
    | succ m ih =>
      intro v hv hz
      by_cases hvz : v = 0
      · rw [hvz]; exact V.zero_mem
      obtain ⟨i, hi, hmin⟩ := exists_min_nonzero c v hvz
      let p : {i // IsPivot W c i} := ⟨i, v, hv, hi, hmin⟩
      let a := v i / pivotRow W c p i
      have hrowi : pivotRow W c p i ≠ 0 := (pivot_spec W c p).2.1
      have hvV : v - a • pivotRow W c p ∈ V := by
        apply ih _ (W.sub_mem hv (W.smul_mem a (pivot_spec W c p).1))
        intro j hj
        have hle : N - (m+1) ≤ c i := by
          by_contra! h
          exact hi (hz i h)
        have hle' : c j ≤ c i := by omega
        rcases lt_or_eq_of_le hle' with hlt | heq
        · simp [hmin j hlt, (pivot_spec W c p).2.2 j hlt]
        · have he : j = i := hc heq
          subst j
          have ha : a * pivotRow W c p i = v i := div_mul_cancel₀ _ hrowi
          simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha, sub_self]
      have hrowV : pivotRow W c p ∈ V :=
        Submodule.subset_span (Set.mem_range_self p)
      have he : v - a • pivotRow W c p + a • pivotRow W c p = v := sub_add_cancel _ _
      rw [← he]
      exact V.add_mem hvV (V.smul_mem a hrowV)
  intro v hv
  exact step N v hv (by simp)

theorem pivot_independent (W : Submodule F (I → F)) (c : I → ℕ) (hc : Function.Injective c) :
    LinearIndependent F (pivotRow W c) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  by_contra hi
  have hne : a ≠ 0 := fun h => hi (congrFun h i)
  obtain ⟨p, hp, hmin⟩ := exists_min_nonzero (fun p : {i // IsPivot W c i} => c p.val) a hne
  have hpval : (∑ j, a j • pivotRow W c j) p.val = 0 := congrFun ha p.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpval
  rw [Finset.sum_eq_single p] at hpval
  · exact (mul_ne_zero hp (pivot_spec W c p).2.1) hpval
  · intro j _ hj
    rcases lt_trichotomy (c j.val) (c p.val) with hlt | he | hgt
    · simp [hmin j hlt]
    · exact (hj (Subtype.ext (hc he))).elim
    · simp [(pivot_spec W c j).2.2 p.val hgt]
  · simp

end CommProbe
