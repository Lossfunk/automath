import Bipartite

open scoped BigOperators
namespace BipartiteContracts.Model
variable {n : ℕ}

def extraL (m : Model n) (x : Choice n) : ℚ :=
  ∑ i, (2*m.costL i) * (1-bit (x.1 i))

def extraR (m : Model n) (x : Choice n) : ℚ :=
  ∑ j, (2*m.costR j) * (1-bit (x.2 j))

theorem extra_bound {c : Fin n → ℚ} (hc : ∀ i, 0 ≤ c i) (x : Fin n → Bool) :
    0 ≤ (∑ i, (2*c i)*(1-bit (x i))) ∧
    (∑ i, (2*c i)*(1-bit (x i))) ≤ 2*∑ i,c i := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (by linarith [hc i])
      (sub_nonneg.mpr (bit_le_one _)))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_nonneg (show 0 ≤ 2*c i by linarith [hc i]) (bit_nonneg (x i))
    linarith

theorem extras (m : Model n) (hv : m.Valid) (x : Choice n) :
    (0 ≤ extraL m x ∧ extraL m x ≤ 2*m.mass) ∧
    (0 ≤ extraR m x ∧ extraR m x ≤ 2*m.mass) := by
  have hnL : 0 ≤ ∑ i,m.costL i := Finset.sum_nonneg (fun i _ => hv.costL i)
  have hnR : 0 ≤ ∑ j,m.costR j := Finset.sum_nonneg (fun j _ => hv.costR j)
  obtain ⟨hL,hL'⟩ := extra_bound hv.costL x.1
  obtain ⟨hR,hR'⟩ := extra_bound hv.costR x.2
  exact ⟨⟨hL,by unfold extraL mass; linarith⟩,⟨hR,by unfold extraR mass; linarith⟩⟩

theorem bit_or (a b : Bool) : bit (a || b) =
    bit a + bit b * (1-bit a) := by cases a <;> cases b <;> simp [bit]

theorem incidentL_calc (m : Model n) (b : Bool) (x : Choice n) :
    incidentL m b x = 2*(∑ i,m.costL i * bit (x.1 i)) + bit b * extraL m x := by
  simp only [incidentL,extraL,bit_or,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem incidentR_calc (m : Model n) (a : Bool) (x : Choice n) :
    incidentR m a x = 2*(∑ i,m.costR i * bit (x.2 i)) + bit a * extraR m x := by
  simp only [incidentR,extraR,Bool.or_comm a,bit_or,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def gain (m : Model n) (t : ℚ) := (5/2-t)*m.gateCost

theorem separated (m : Model n) (t : ℚ) (a b : Bool) (x : Choice n) :
    utility m.step t (extendChoice a b x) =
      utility m (3*t-6) x +
      (gain m t + extraR m x)*bit a + (gain m t + extraL m x)*bit b := by
  rw [step_utility,incidentL_calc,incidentR_calc]
  simp only [utility,expense,gain]
  ring

theorem fixed_early (m : Model n) (t : ℚ) (x : Choice n) :
    utility m.step t (extendChoice true true x) =
      utility m (3*t-4) x + (2*gain m t+2*m.mass) := by
  rw [step_utility]
  simp only [gain,incidentL,incidentR, Bool.or_true,Bool.true_or,bit,mul_one,← Finset.mul_sum,mass]
  ring

theorem fixed_late (m : Model n) (t : ℚ) (x : Choice n) :
    utility m.step t (extendChoice false false x) =
      utility m (3*t-6) x := by simp [separated,bit]

theorem early_repair (m : Model n) (hv : m.Valid) {t : ℚ} (ht : t ≤ 7/3)
    (a b : Bool) (x : Choice n) (hab : a ≠ true ∨ b ≠ true) :
    utility m.step t (extendChoice a b x) <
    utility m.step t (extendChoice true true x) := by
  have hc : 0 < m.gateCost := by
    unfold gateCost
    linarith [mass_nonneg m hv]
  have ht' : 0 < 5/2-t := by linarith
  have g : 0 < gain m t := mul_pos ht' hc
  obtain ⟨⟨hl,_⟩,⟨hr,_⟩⟩ := extras m hv x
  have h1 : 0<gain m t + extraL m x := by linarith
  have h2 : 0<gain m t + extraR m x := by linarith
  rw [separated,separated]
  cases a <;> cases b <;> simp [bit] at hab ⊢ <;> linarith

theorem late_repair (m : Model n) (hv : m.Valid) {t : ℚ} (ht : 8/3 ≤ t)
    (a b : Bool) (x : Choice n) (hab : a ≠ false ∨ b ≠ false) :
    utility m.step t (extendChoice a b x) <
    utility m.step t (extendChoice false false x) := by
  obtain ⟨⟨_,hl⟩,⟨_,hr⟩⟩ := extras m hv x
  have hs : (5/2-t)*m.gateCost ≤ (-1/6)*m.gateCost :=
    mul_le_mul_of_nonneg_right (by linarith) (gate_nonneg m hv)
  have h1 : gain m t + extraL m x < 0 := by
    unfold gain
    unfold gateCost at hs ⊢
    linarith
  have h2 : gain m t + extraR m x < 0 := by
    unfold gain
    unfold gateCost at hs ⊢
    linarith
  rw [separated,separated]
  cases a <;> cases b <;> simp [bit] at hab ⊢ <;> linarith

/-- Every old strict optimum occurs in the early window, with both new gates on. -/
theorem lift_early (m : Model n) (hv : m.Valid) {t : ℚ} (ht : t≤7/3) {x : Choice n}
    (hx : strictWinner m (3*t-4) x) :
    strictWinner m.step t (extendChoice true true x) := by
  intro y hy
  let z := oldChoice y
  have h : utility m.step t (extendChoice true true z) ≤
      utility m.step t (extendChoice true true x) := by
    rw [fixed_early,fixed_early]
    by_cases he : z=x
    · rw [he]
    · exact add_le_add_right (hx z he).le _
  by_cases hg : y.1 0=true ∧ y.2 0=true
  · have hyy : extendChoice true true z=y := by
      have hh := choice_eta y
      rwa [hg.1,hg.2] at hh
    have hxz : z≠x := fun he => hy (hyy.symm.trans (congrArg _ he))
    rw [← hyy,fixed_early,fixed_early]
    exact add_lt_add_right (hx z hxz) _
  · have hh := early_repair m hv ht (y.1 0) (y.2 0) z (not_and_or.mp hg)
    rw [choice_eta] at hh
    exact hh.trans_le h

/-- Every old strict optimum occurs again in the late window, with both gates off. -/
theorem lift_late (m : Model n) (hv : m.Valid) {t : ℚ} (ht : 8/3≤t) {x : Choice n}
    (hx : strictWinner m (3*t-6) x) :
    strictWinner m.step t (extendChoice false false x) := by
  intro y hy
  let z := oldChoice y
  have h : utility m.step t (extendChoice false false z) ≤
      utility m.step t (extendChoice false false x) := by
    rw [fixed_late,fixed_late]
    by_cases he : z=x
    · rw [he]
    · exact (hx z he).le
  by_cases hg : y.1 0=false ∧ y.2 0=false
  · have hyy : extendChoice false false z=y := by
      have hh := choice_eta y
      rwa [hg.1,hg.2] at hh
    have hxz : z≠x := fun he => hy (hyy.symm.trans (congrArg _ he))
    rw [← hyy,fixed_late,fixed_late]
    exact hx z hxz
  · have hh := late_repair m hv ht (y.1 0) (y.2 0) z (not_and_or.mp hg)
    rw [choice_eta] at hh
    exact hh.trans_le h

end BipartiteContracts.Model
