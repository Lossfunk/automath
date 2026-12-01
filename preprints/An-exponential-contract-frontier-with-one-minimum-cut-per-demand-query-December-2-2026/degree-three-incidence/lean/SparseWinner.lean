import SparseDegree

open scoped BigOperators
namespace BipartiteContracts.Sparse
open Model (bit)

def penalty (m : Model n) : ℚ := m.totalReward+3*m.mass+1

theorem baseReward_bounds (m : Model n) (hv : m.Valid) (z : State n) :
    0 ≤ baseReward m z ∧ baseReward m z ≤ m.totalReward := by
  have hb (v : ℚ) (hv : 0≤v) (b : Bool) : 0≤v*bit b ∧ v*bit b≤v := by
    exact ⟨mul_nonneg hv (Model.bit_nonneg _),
      by simpa using mul_le_mul_of_nonneg_left (Model.bit_le_one b) hv⟩
  unfold baseReward Model.totalReward
  exact ⟨add_nonneg (add_nonneg
    (Finset.sum_nonneg fun i _ => (hb _ (hv.left i) _).1)
    (Finset.sum_nonneg fun j _ => (hb _ (hv.right j) _).1))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hb _ (hv.edge i j) _).1),
    add_le_add (add_le_add
    (Finset.sum_le_sum fun i _ => (hb _ (hv.left i) _).2)
    (Finset.sum_le_sum fun j _ => (hb _ (hv.right j) _).2))
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hb _ (hv.edge i j) _).2)⟩

theorem old_expense_bounds (m : Model n) (hv : m.Valid) (x : Model.Choice n) :
    0 ≤ Model.expense m x ∧ Model.expense m x ≤ m.mass := by
  constructor
  · exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hv.costL i) (Model.bit_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hv.costR i) (Model.bit_nonneg _))
  · apply add_le_add <;>
      apply Finset.sum_le_sum <;> intro i _ <;>
      first
      | simpa using mul_le_mul_of_nonneg_left (Model.bit_le_one _) (hv.costL i)
      | simpa using mul_le_mul_of_nonneg_left (Model.bit_le_one _) (hv.costR i)

theorem penalty_pos (m : Model n) (hv : m.Valid) : 0 < penalty m := by
  unfold penalty
  have ⟨hl,hu⟩ := baseReward_bounds m hv (fun _ => false)
  linarith [m.mass_nonneg hv]

theorem baseReward_lift (m : Model n) (x : Model.Choice n) :
    baseReward m (lift x) = Model.reward m x := rfl

def shift (n : ℕ) (H t : ℚ) : ℚ :=
  (Fintype.card (Original n):ℚ) * ((n:ℚ)*(2*((4-t)*H)))

theorem utility_lift (m : Model n) (H t : ℚ) (x : Model.Choice n) :
    utility m H t (lift x) = Model.utility m t x + shift n H t := by
  rw [utility_expand,baseReward_lift,read_lift]
  simp [path_lift,Path.weight_straight,shift,Model.utility,nsmul_eq_mul]

theorem sum_bad_le (z : State n) {H t : ℚ}
    (hH : 0 ≤ H) (h₂ : 2≤t) (h₃ : t≤3) (v₀ : Original n)
    (hv : ¬(path z v₀).good) :
      (∑ v, (path z v).weight H t) ≤ shift n H t-H := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun v (_ : v ∈ Finset.univ) =>
    (path z v).weight_bound hH h₂ h₃)
  have hp : 1 ≤ ∑ v : Original n, (path z v).badCount :=
    ((path z v₀).one_le_badCount hv).trans
      (Finset.single_le_sum (f := fun v => (path z v).badCount)
        (fun v _ => (path z v).badCount_nonneg) (Finset.mem_univ v₀))
  have hj := mul_le_mul_of_nonneg_right hp hH
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.sum_mul] at hh
  unfold shift
  linarith only [hh,hj]

theorem incoherent_loses (m : Model n) (hm : m.Valid) {t : ℚ} (h₂ : 2≤t) (h₃ : t≤3)
    (z : State n) (v : Original n) (hv : ¬(path z v).good) (x : Model.Choice n) :
    utility m (penalty m) t z < utility m (penalty m) t (lift x) := by
  rw [utility_expand, utility_lift]
  have h := sum_bad_le z (penalty_pos m hm).le h₂ h₃ v hv
  have ht : 0≤t := by linarith
  have h₁ := mul_nonneg ht (old_expense_bounds m hm (read z)).1
  have h₂' := mul_le_mul_of_nonneg_left (old_expense_bounds m hm x).2 ht
  have h₃' := mul_le_mul_of_nonneg_right h₃ (m.mass_nonneg hm)
  unfold Model.utility penalty at *
  linarith only [h,h₁,h₂',h₃',(baseReward_bounds m hm z).2,(m.reward_bounds hm x).1]

def Strict (m : Model n) (H t : ℚ) (z : State n) : Prop :=
  ∀ y : State n, y ≠ z → utility m H t y < utility m H t z

theorem strict_iff (m : Model n) (hm : m.Valid) {t : ℚ} (h₂ : 2≤t) (h₃ : t≤3)
    (x : Model.Choice n) :
    Strict m (penalty m) t (lift x) ↔ Model.strictWinner m t x := by
  classical
  constructor
  · intro h y hy
    have hn : lift y ≠ lift x := by
      intro e; exact hy (by simpa [read_lift] using congrArg read e)
    have hh := h (lift y) hn
    simpa only [utility_lift,add_lt_add_iff_right] using hh
  · intro h z hz
    by_cases hg : ∀ v, (path z v).good
    · have e := coherent_eq_lift z hg
      rw [e] at hz ⊢
      rw [utility_lift,utility_lift,add_lt_add_iff_right]
      exact h (read z) (fun h => hz (congrArg lift h))
    · push_neg at hg
      obtain ⟨v,hv⟩ := hg
      exact incoherent_loses m hm h₂ h₃ z v hv x

theorem elementWeight_nonneg (m : Model n) (h : m.Valid) (e : Element n) :
    0 ≤ elementWeight m (penalty m) e := by
  rcases e with ⟨b,i⟩|⟨⟨i,j⟩|w⟩
  · cases b
    · exact h.left i
    · exact h.right i
  · exact h.edge i j
  · exact mul_nonneg (by norm_num) (penalty_pos m h).le

theorem actionCost_nonneg (m : Model n) (h : m.Valid) (a : Action n) :
    0 ≤ actionCost m (penalty m) a := by
  unfold actionCost
  apply add_nonneg
  · split
    · unfold oldCost
      split
      · exact h.costR _
      · exact h.costL _
    · exact le_rfl
  · exact Finset.sum_nonneg (fun _ _ => (penalty_pos m h).le)

def witness (n : ℕ) (x : Fin n → Bool) : State n :=
  lift (Model.diagonal x)

theorem witness_injective (n : ℕ) : Function.Injective (witness n) := by
  intro x y h
  exact congrArg Prod.fst (show Model.diagonal x = Model.diagonal y from
    by simpa [witness,read_lift] using congrArg read h)

noncomputable def pieces (n : ℕ) : Finset (ℚ × ℚ) :=
  Finset.univ.image fun x : Fin n → Bool =>
    (coverage (Model.family n) (penalty (Model.family n)) (witness n x),
      expense (Model.family n) (penalty (Model.family n)) (witness n x))

theorem witness_strict (n : ℕ) (x : Fin n → Bool) :
    Strict (Model.family n) (penalty (Model.family n)) (Model.time x) (witness n x) :=
  (strict_iff _ (Model.family_valid n) (Model.time_bounds x).1 (Model.time_bounds x).2 _).mpr
    (Model.all_diagonal_strict x)

theorem card_pieces (n : ℕ) : (pieces n).card = 2^n := by
  classical
  unfold pieces
  rw [Finset.card_image_of_injOn]
  · simp [Fintype.card_fun]
  · intro x _ y _ he
    by_contra hne
    have hn : witness n y ≠ witness n x := fun he => hne ((witness_injective n he).symm)
    have h := witness_strict n x (witness n y) hn
    unfold utility at h
    have hl := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    dsimp only at hl hr
    rw [hl,hr] at h
    exact lt_irrefl _ h

/-- Exact lower bound for bipartite coverage of action incidence at most three.
The lines counted here each strictly win at a rational parameter in (2,3). -/
theorem degree_three_frontier (n : ℕ) :
    Fintype.card (Action n) = 4*n^2+2*n ∧
    (∀ a : Action n, (incidentSet a).card ≤ 3) ∧
    (∀ e : Element n, (endpoints e).1 = (endpoints e).2 ∨
      side (endpoints e).1 ≠ side (endpoints e).2) ∧
    (∀ e : Element n, 0 ≤ elementWeight (Model.family n) (penalty (Model.family n)) e) ∧
    (∀ a : Action n, 0 ≤ actionCost (Model.family n) (penalty (Model.family n)) a) ∧
    (pieces n).card = 2^n ∧
    ∀ q ∈ pieces n, ∃ x : Fin n → Bool,
      (coverage (Model.family n) (penalty (Model.family n)) (witness n x),
       expense (Model.family n) (penalty (Model.family n)) (witness n x)) = q ∧
      (2 < Model.time x ∧ Model.time x < 3) ∧
      Strict (Model.family n) (penalty (Model.family n)) (Model.time x) (witness n x) := by
  refine ⟨count_actions n,degree_three,endpoints_bipartite,
    elementWeight_nonneg _ (Model.family_valid n),actionCost_nonneg _ (Model.family_valid n),card_pieces n,?_⟩
  intro q h
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
  exact ⟨x,hx,Model.time_open x,witness_strict n x⟩

end BipartiteContracts.Sparse
#print axioms BipartiteContracts.Sparse.degree_three_frontier
#print axioms BipartiteContracts.Sparse.strict_iff
