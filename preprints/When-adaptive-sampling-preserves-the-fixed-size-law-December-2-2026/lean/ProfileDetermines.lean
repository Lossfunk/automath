import HoldoutMoments
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Stratified
variable {I X : Type*} [DecidableEq I] [DecidableEq X] [Fintype I]
open scoped BigOperators

theorem binomial_upper_triangular (grid : Finset (I→ℕ)) (z : (I→ℕ)→ℤ)
    (h : ∀ m ∈ grid, (∑ a ∈ grid, z a * (binomialProbe a m : ℤ)) = 0) :
    ∀ a∈grid,z a=0 := by
  classical
  by_contra! hn
  let G := grid.filter (fun a=>z a≠0)
  have hh : G.Nonempty := by
    obtain ⟨a,ha,hx⟩ := hn
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hx⟩⟩
  obtain ⟨a,ha,hmax⟩ := G.exists_max_image (fun a=>∑ i,a i) hh
  have hag := Finset.mem_filter.mp ha
  have hv (b : I→ℕ) (hb : b∈grid) (he : b≠a) :
      z b * (binomialProbe b a : ℤ)=0 := by
    by_cases hz : z b=0
    · simp [hz]
    by_cases hab : ∀ i,a i≤b i
    · have hStrict : ∃ i,a i<b i := by
        by_contra! hc
        apply he
        funext i
        exact le_antisymm (hc i) (hab i)
      obtain ⟨i,hi⟩ := hStrict
      have hsum : (∑ i,a i)<∑ i,b i :=
        Finset.sum_lt_sum (fun i _=>hab i) ⟨i,Finset.mem_univ i,hi⟩
      exact False.elim ((not_lt_of_ge (hmax b (Finset.mem_filter.mpr ⟨hb,hz⟩))) hsum)
    · push_neg at hab
      obtain ⟨i,hi⟩ := hab
      have hP : binomialProbe b a = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)
      simp [hP]
  have hz := h a hag.1
  rw [Finset.sum_eq_single_of_mem a hag.1 hv] at hz
  simp [binomialProbe] at hz
  exact hag.2 hz

def shapeGrid (N : I→ℕ) : Finset (I→ℕ) :=
  Fintype.piFinset (fun i=>Finset.range (N i+1))

theorem observed_in_grid (A : State I X→State I X) (pop S : State I X) :
    observed A pop S ∈ shapeGrid (sizes pop) := by
  rw [shapeGrid,Fintype.mem_piFinset]
  intro i
  apply Finset.mem_range.mpr
  have hl : (available A pop S i).card ≤ (pop i).card :=
    Finset.card_le_card (Finset.inter_subset_left.trans Finset.sdiff_subset)
  change (available A pop S i).card < (pop i).card+1
  omega

def freq (A : State I X→State I X) (pop : State I X) (r a : I→ℕ) : ℕ :=
  ((samples pop r).filter (fun S=>observed A pop S=a)).card

theorem grouped_moment (A : State I X→State I X) (pop : State I X) (r m : I→ℕ) :
    (∑ a ∈ shapeGrid (sizes pop), (freq A pop r a : ℤ) * (binomialProbe a m : ℤ)) =
      ((∑ S ∈ samples pop r, binomialProbe (observed A pop S) m : ℕ) : ℤ) := by
  push_cast
  rw [← Finset.sum_fiberwise_of_maps_to (fun S _=>observed_in_grid A pop S)
    (fun S => (binomialProbe (observed A pop S) m : ℤ))]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [freq]
  symm
  rw [Finset.sum_congr rfl (show ∀ s∈(samples pop r).filter (fun s=>observed A pop s=a),
      (binomialProbe (observed A pop s) m : ℤ)=(binomialProbe a m : ℤ) from fun s hs=>by
        rw [(Finset.mem_filter.mp hs).2])]
  simp

/-- The complete finite-population distribution of the vector of unseen accepted counts
is identified by the deterministic per-stratum basis-size profile, not its basis identities. -/
theorem same_profile_same_law (B C : BasisScheme I X) (A D : State I X→State I X)
    (p : projective B A) (q : projective C D) (pop pop' : State I X)
    (hpop : sizes pop=sizes pop') (r : I→ℕ)
    (d : (I→ℕ)→I→ℕ) (hd : B.sized d) (hd' : C.sized d) (a : I→ℕ) :
    freq A pop r a = freq D pop' r a := by
  by_cases ha : a∈shapeGrid (sizes pop)
  · have he := binomial_upper_triangular (shapeGrid (sizes pop))
      (fun a => (freq A pop r a : ℤ) - (freq D pop' r a : ℤ)) ?_ a ha
    · exact Int.ofNat_inj.mp (sub_eq_zero.mp he)
    · intro m hm
      simp only [sub_mul,Finset.sum_sub_distrib]
      have hD := grouped_moment D pop' r m
      rw [← hpop] at hD
      have h1 (T : State I X) (hT : sizes T=r+m) :
          sizes (B.basis T)=d (r+m) := by
        funext i
        rw [← hT]
        exact hd T i
      have h2 (T : State I X) (hT : sizes T=r+m) :
          sizes (C.basis T)=d (r+m) := by
        funext i
        rw [← hT]
        exact hd' T i
      rw [grouped_moment A pop r m,hD,
        exact_binomial_moments B A p pop r m (d (r+m)) h1,
        exact_binomial_moments C D q pop' r m (d (r+m)) h2,hpop,sub_self]
  · have hz (A : State I X→State I X) (P : State I X)
        (h : a∉shapeGrid (sizes P)) : freq A P r a=0 := by
      apply Finset.card_eq_zero.mpr
      refine Finset.eq_empty_iff_forall_not_mem.mpr ?_
      intro s hs
      exact h ((Finset.mem_filter.mp hs).2 ▸ observed_in_grid A P s)
    rw [hz A pop ha,hz D pop' (by simpa only [hpop] using ha)]

end Stratified
#print axioms Stratified.binomial_upper_triangular
#print axioms Stratified.same_profile_same_law
