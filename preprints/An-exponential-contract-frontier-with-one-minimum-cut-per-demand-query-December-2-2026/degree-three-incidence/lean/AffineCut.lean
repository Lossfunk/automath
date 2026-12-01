import Cut

open scoped BigOperators
namespace BipartiteContracts.Model
variable {n : ℕ}

/-- For the contract price ray, use truly affine terminal capacities. They
stay nonnegative when t≥0; all cross edges have fixed capacities. -/
def affineCut (m : Model n) (t : ℚ) (s : Choice n) : ℚ :=
  ((∑ i, (m.left i * bit (s.1 i) + t*m.costL i * bit (!(s.1 i)))) +
    ∑ j, (t*m.costR j * bit (s.2 j) + m.right j * bit (!(s.2 j)))) +
    ∑ i, ∑ j, m.edge i j * bit (s.1 i && !(s.2 j))

theorem affine_identity (m : Model n) (t : ℚ) (x : Choice n) :
    affineCut m t (cutState x) = totalReward m - utility m t x := by
  have he (i j : Fin n) :
      m.edge i j * bit ((!(x.1 i)) && (!(x.2 j))) =
        m.edge i j - m.edge i j * bit (x.1 i || x.2 j) := by
    have hc : bit ((!(x.1 i)) && (!(x.2 j))) = 1-bit (x.1 i || x.2 j) := by
      linarith [nor_bit (x.1 i) (x.2 j)]
    rw [hc]; ring
  simp only [affineCut,cutState, Bool.not_not,he,not_bit,mul_sub,mul_one,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,
    totalReward,utility,expense,reward]
  ring

theorem exponential_affine_cuts (n : ℕ) (x : Fin n → Bool) :
    ∀ s ≠ cutState (diagonal x),
      affineCut (family n) (time x) (cutState (diagonal x)) <
      affineCut (family n) (time x) s := by
  intro s hs
  have hx : cutState s ≠ diagonal x := by
    intro h
    exact hs (by rw [← h,cutState_twice])
  have he := all_diagonal_strict x (cutState s) hx
  have hh := affine_identity (family n) (time x) (cutState s)
  rw [cutState_twice] at hh
  rw [affine_identity,hh]
  exact sub_lt_sub_left he _

end BipartiteContracts.Model
#print axioms BipartiteContracts.Model.exponential_affine_cuts
