import Lean

/-- For forward traversal a column p changes only p+1 .. p+kd. -/
theorem lower_far_unchanged (p j i kd : Int)
    (hp : p ≤ j) (hi : j + kd < i) :
    ¬ (p < i ∧ i ≤ p + kd) := by omega

/-- For reverse traversal a column p changes only p-kd .. p-1. -/
theorem upper_far_unchanged (p j i kd : Int)
    (hp : j ≤ p) (hi : i < j - kd) :
    ¬ (p - kd ≤ i ∧ i < p) := by omega

def Maximizes (v : Int → Int) (inside : Int → Prop) (k : Int) : Prop :=
  inside k ∧ ∀ i, inside i → v i ≤ v k

/-- g models any common order-preserving magnitude map on the untouched entries:
positive scaling with monotone rounding, underflow ties, or a reset to zero. -/
theorem argmax_transform (v g : Int → Int) (s : Int → Prop) (k : Int)
    (hg : ∀ a b, a ≤ b → g a ≤ g b) (hk : Maximizes v s k) :
    Maximizes (fun i => g (v i)) s k := by
  exact ⟨hk.1, fun i hi => hg _ _ (hk.2 i hi)⟩

theorem reset_constant (v : Int → Int) (s : Int → Prop) (k : Int) (hk : Maximizes v s k) :
    Maximizes (fun _ => 0) s k :=
  argmax_transform v (fun _ => 0) s k (fun _ _ _ => Int.le_refl _) hk

theorem join_max (v : Int → Int) (near far : Int → Prop) (a b : Int)
    (ha : Maximizes v near a) (hb : Maximizes v far b) :
    (∃ k, Maximizes v (fun i => near i ∨ far i) k ∧ v k = max (v a) (v b)) := by
  by_cases h : v a ≤ v b
  · refine ⟨b, ⟨Or.inr hb.1, ?_⟩, ?_⟩
    · intro i hi
      cases hi with
      | inl hin => exact Int.le_trans (ha.2 i hin) h
      | inr hif => exact hb.2 i hif
    · omega
  · refine ⟨a, ⟨Or.inl ha.1, ?_⟩, ?_⟩
    · intro i hi
      cases hi with
      | inl hin => exact ha.2 i hin
      | inr hif => have hv := hb.2 i hif; omega
    · omega

#print axioms lower_far_unchanged
#print axioms upper_far_unchanged
#print axioms argmax_transform
#print axioms reset_constant
#print axioms join_max

/-- A single pass builds the prefix/suffix cache by adjoining one index. -/
theorem extend_cache (v : Int → Int) (s : Int → Prop) (k i : Int)
    (h : Maximizes v s k) :
    Maximizes v (fun j => s j ∨ j = i) (if v k < v i then i else k) := by
  by_cases hi : v k < v i
  · simp only [if_pos hi]
    refine ⟨Or.inr rfl, ?_⟩
    intro j hj
    cases hj with
    | inl hs => have hh := h.2 j hs; omega
    | inr he => subst j; omega
  · simp only [if_neg hi]
    refine ⟨Or.inl h.1, ?_⟩
    intro j hj
    cases hj with
    | inl hs => exact h.2 j hs
    | inr he => subst j; omega

#print axioms extend_cache
