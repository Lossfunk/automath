import SparseCut

open scoped BigOperators
namespace BipartiteContracts.Sparse
open Model (bit)

def Best (f : α → ℚ) (x : α) : Prop := ∀ y, f y ≤ f x

theorem lift_best_iff (m : Model n) (hm : m.Valid) {t : ℚ} (h₂ : 2≤t) (h₃ : t≤3)
    (z : State n) :
    Best (utility m (penalty m) t) z ↔
      z = lift (read z) ∧ Best (Model.utility m t) (read z) := by
  classical
  constructor
  · intro h
    have hg : ∀ v, (path z v).good := by
      by_contra hn
      push_neg at hn
      obtain ⟨v,hv⟩ := hn
      exact not_lt_of_ge (h (lift (read z))) (incoherent_loses m hm h₂ h₃ z v hv _)
    have e := coherent_eq_lift z hg
    refine ⟨e,?_⟩
    intro x
    have aux := h (lift x)
    conv_rhs at aux => rw [e]
    simpa only [utility_lift,add_le_add_iff_right] using aux
  · rintro ⟨e,h⟩ y
    by_cases hg : ∀ v, (path y v).good
    · have ey := coherent_eq_lift y hg
      conv_lhs => rw [ey]
      conv_rhs => rw [e]
      rw [utility_lift,utility_lift,add_le_add_iff_right]
      exact h (read y)
    · push_neg at hg
      obtain ⟨v,hv⟩ := hg
      conv_rhs => rw [e]
      exact (incoherent_loses m hm h₂ h₃ y v hv _).le

theorem coverage_bounds (m : Model n) (hm : m.Valid) (z : State n) :
    0 ≤ coverage m (penalty m) z ∧ coverage m (penalty m) z ≤ totalWeight m (penalty m) := by
  unfold coverage totalWeight
  exact ⟨Finset.sum_nonneg fun e _ => mul_nonneg (elementWeight_nonneg m hm e) (Model.bit_nonneg _),
    Finset.sum_le_sum fun e _ => by
      simpa using mul_le_mul_of_nonneg_left (Model.bit_le_one _) (elementWeight_nonneg m hm e)⟩

noncomputable def scale (m : Model n) : ℚ := 1+totalWeight m (penalty m)

theorem scale_pos (m : Model n) (hm : m.Valid) : 0 < scale m := by
  unfold scale
  have ⟨hl,hu⟩ := coverage_bounds m hm (fun _ => false)
  linarith

noncomputable def probability (m : Model n) (z : State n) : ℚ := coverage m (penalty m) z / scale m

theorem probability_bounds (m : Model n) (hm : m.Valid) (z : State n) :
    0 ≤ probability m z ∧ probability m z ≤ 1 := by
  unfold probability
  have ⟨hl,hu⟩ := coverage_bounds m hm z
  exact ⟨div_nonneg hl (scale_pos m hm).le,(div_le_iff₀ (scale_pos m hm)).mpr (by unfold scale; linarith)⟩

noncomputable def payoff (m : Model n) (alpha : ℚ) (z : State n) : ℚ :=
  alpha*probability m z - expense m (penalty m) z / scale m

theorem payoff_utility (m : Model n) (hm : m.Valid) {t : ℚ} (ht : 0<t) (z : State n) :
    payoff m t⁻¹ z = (t * scale m)⁻¹ * utility m (penalty m) t z := by
  have hp := scale_pos m hm
  unfold payoff probability utility
  field_simp
  <;> ring

theorem strict_contract (n : ℕ) (x : Fin n → Bool) : ∃ α : ℚ, 0<α ∧ α<1 ∧
    ∀ z : State n, z ≠ witness n x →
      payoff (Model.family n) α z < payoff (Model.family n) α (witness n x) := by
  have ht := Model.time_open x
  have hp : 0 < Model.time x := by linarith [ht.1]
  refine ⟨(Model.time x)⁻¹,inv_pos.mpr hp,(inv_lt_one₀ hp).mpr (by linarith [ht.1]),?_⟩
  intro z hz
  rw [payoff_utility _ (Model.family_valid n) hp,payoff_utility _ (Model.family_valid n) hp]
  exact mul_lt_mul_of_pos_left (witness_strict n x z hz)
    (inv_pos.mpr (mul_pos hp (scale_pos _ (Model.family_valid n))))

theorem integral_penalty (m : Model n) (h : m.NaturalData) : Model.Natural (penalty m) := by
  apply Model.natural_add _ (Model.natural_const 1)
  apply Model.natural_add
  · exact Model.natural_add (Model.natural_add (Model.natural_sum h.left) (Model.natural_sum h.right))
      (Model.natural_sum fun i => Model.natural_sum (h.edge i))
  · exact Model.natural_scale (Model.natural_add (Model.natural_sum h.costL) (Model.natural_sum h.costR)) 3

theorem integral_data (m : Model n) (h : m.NaturalData) :
    (∀ e : Element n, Model.Natural (elementWeight m (penalty m) e)) ∧
    (∀ a : Action n, Model.Natural (actionCost m (penalty m) a)) := by
  constructor
  · rintro (⟨b,i⟩|⟨⟨i,j⟩|w⟩)
    · cases b
      · exact h.left i
      · exact h.right i
    · exact h.edge i j
    · exact Model.natural_scale (integral_penalty m h) 4
  · intro a
    unfold actionCost
    apply Model.natural_add
    · split
      · unfold oldCost
        split
        · exact h.costR _
        · exact h.costL _
      · exact Model.natural_zero
    · simp only [Finset.sum_const,nsmul_eq_mul]
      exact Model.natural_scale (integral_penalty m h) _

end BipartiteContracts.Sparse
#print axioms BipartiteContracts.Sparse.lift_best_iff
#print axioms BipartiteContracts.Sparse.strict_contract
#print axioms BipartiteContracts.Sparse.integral_data

#print axioms BipartiteContracts.Sparse.probability_bounds
