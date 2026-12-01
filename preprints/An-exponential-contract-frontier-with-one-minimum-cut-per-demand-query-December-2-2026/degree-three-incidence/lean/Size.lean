import Undirected

open scoped BigOperators
namespace BipartiteContracts.Model
variable {n : ℕ}

theorem mass_step (m : Model n) : m.step.mass = 27*m.mass+12 := by
  simp only [mass,step,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum,gateCost]
  ring

theorem weight_step (m : Model n) : m.step.totalReward = m.totalReward + 66*m.mass+30 := by
  simp only [totalReward,step,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_add,
    Finset.sum_add_distrib,← Finset.mul_sum,gateCost,mass]
  ring

theorem size_bound (n : ℕ) : 2*(family n).mass + 1 ≤ (27:ℚ)^n ∧
    (family n).totalReward ≤ 3*(27:ℚ)^n := by
  induction n with
  | zero => norm_num [family,empty,mass,totalReward]
  | succ n ih =>
    change 2*(family n).step.mass+1 ≤ (27:ℚ)^(n+1) ∧
      (family n).step.totalReward ≤ 3*(27:ℚ)^(n+1)
    rw [mass_step,weight_step,pow_succ]
    have hp : 0<(27:ℚ)^n := pow_pos (by norm_num) n
    exact ⟨by linarith [ih.1],by linarith [ih.1,ih.2]⟩

def Natural (q : ℚ) : Prop := ∃ k : ℕ, (k:ℚ) = q

theorem natural_add {a b : ℚ} (h : Natural a) (k : Natural b) : Natural (a+b) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j,Nat.cast_add ..⟩

theorem natural_sum {I : Type*} [Fintype I] {q : I → ℚ}
    (h : ∀ i,Natural (q i)) : Natural (∑ i,q i) := by
  classical
  choose k hk using h
  exact ⟨∑ i,k i,by rw [Nat.cast_sum]; simp [hk]⟩

theorem natural_const (k : ℕ) : Natural (k:ℚ) := ⟨k,rfl⟩
theorem natural_zero : Natural 0 := by simpa using natural_const 0

theorem natural_scale {a : ℚ} (h : Natural a) (k : ℕ) : Natural ((k:ℚ)*a) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨k*i,Nat.cast_mul ..⟩

structure NaturalData (m : Model n) : Prop where
  left : ∀ i, Natural (m.left i)
  right : ∀ j, Natural (m.right j)
  edge : ∀ i j, Natural (m.edge i j)
  costL : ∀ i, Natural (m.costL i)
  costR : ∀ j, Natural (m.costR j)

theorem natural_step (m : Model n) (h : m.NaturalData) : m.step.NaturalData := by
  have hm : Natural m.mass := natural_add (natural_sum h.costL) (natural_sum h.costR)
  have hc : Natural m.gateCost := by
    unfold gateCost
    exact natural_add (natural_scale hm 12) (natural_const 6)
  have hp : Natural (5*m.gateCost/2) := by
    have eq : 5*m.gateCost/2=30*m.mass+15 := by unfold gateCost; ring
    rw [eq]
    exact natural_add (natural_scale hm 30) (natural_const 15)
  constructor
  · intro i
    exact Fin.cases (by simpa [step] using hp) (fun j =>
      by simpa [step] using natural_add (h.left j) (natural_scale (h.costL j) 4)) i
  · intro i
    exact Fin.cases (by simpa [step] using hp) (fun j =>
      by simpa [step] using natural_add (h.right j) (natural_scale (h.costR j) 4)) i
  · intro i j
    refine Fin.cases (Fin.cases ?_ (fun k => ?_) j) (fun k => Fin.cases ?_ (fun l => ?_) j) i
    · simpa [step] using natural_zero
    · simpa [step] using natural_scale (h.costR k) 2
    · simpa [step] using natural_scale (h.costL k) 2
    · simpa [step] using h.edge k l
  · intro i
    exact Fin.cases (by simpa [step] using hc) (fun j =>
      by simpa [step] using natural_scale (h.costL j) 3) i
  · intro i
    exact Fin.cases (by simpa [step] using hc) (fun j =>
      by simpa [step] using natural_scale (h.costR j) 3) i

theorem size_integral (n : ℕ) : (family n).NaturalData := by
  induction n with
  | zero => constructor <;> intro i <;> exact Fin.elim0 i
  | succ n ih => exact natural_step _ ih

end BipartiteContracts.Model
#print axioms BipartiteContracts.Model.size_bound
#print axioms BipartiteContracts.Model.size_integral
