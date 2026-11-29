import NearFullField

namespace PrescribedRS
open Matrix
open scoped BigOperators

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {k : ℕ}

/-- Choose the pivot weight of each row from its own pair of admissible
scalars.  Unlike a uniform pair, the choices may come from avoiding bad
parameters specific to the erasure circuits meeting each row. -/
theorem pivotRows_local_choices (A B : Matrix (Fin k) (Fin k) K)
    (hA : A.det ≠ 0) (u v : Fin k → F) (huv : ∀ i, u i ≠ v i) :
    ∃ c : Fin k → F, (∀ i, c i = u i ∨ c i = v i) ∧
      (Matrix.of (fun i => algebraMap F K (c i) • A i + B i)).det ≠ 0 := by
  classical
  have hStage (I : Finset (Fin k)) : ∃ c : Fin k → F,
      (∀ i, c i = u i ∨ c i = v i) ∧ (stage A B I c).det ≠ 0 := by
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨u, fun _ => Or.inl rfl, ?_⟩
      have he : stage A B ∅ u = A := by ext i j; simp [stage]
      rw [he]
      exact hA
    | @insert i I hi ih =>
      obtain ⟨c, hc, hcur⟩ := ih
      let cur := stage A B I c
      obtain ⟨a, ha, hnext⟩ := replace_two cur i (B i) hcur (u i) (v i) (huv i)
      refine ⟨Function.update c i a, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          simpa using ha
        · simpa [Function.update_of_ne hj] using hc j
      · convert hnext using 2
        ext j q
        by_cases hj : j = i
        · subst j
          simp [stage, cur, hi]
        · simp [stage, cur, hj, Function.update_of_ne hj, Matrix.updateRow_ne]
  obtain ⟨c, hc, h⟩ := hStage Finset.univ
  refine ⟨c,hc,?_⟩
  simpa [stage] using h

/-- With a quadratic basis, one circuit can exclude at most one ordered
pair of the scalar choices.  When the circuit misses some support sites
but not all, it excludes no nonzero scalar pair. -/
theorem quadratic_bad_pair (theta : K)
    (hLin : ∀ x y : F, algebraMap F K x + algebraMap F K y * theta = 0 → x = 0 ∧ y = 0)
    (a b c u lam : F) (hu : u ≠ 0) (hl : lam ≠ 0)
    (hSome : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h : algebraMap F K (u*a+c) + algebraMap F K (lam*b+c)*theta = 0) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ u = -c/a ∧ lam = -c/b := by
  obtain ⟨h₁,h₂⟩ := hLin _ _ h
  have hc : c ≠ 0 := by
    intro he
    have ha : a = 0 := by
      rw [he,add_zero] at h₁
      exact (mul_eq_zero.mp h₁).resolve_left hu
    have hb : b = 0 := by
      rw [he,add_zero] at h₂
      exact (mul_eq_zero.mp h₂).resolve_left hl
    simp [ha,hb,he] at hSome
  have ha : a ≠ 0 := by intro he; exact hc (by simpa [he] using h₁)
  have hb : b ≠ 0 := by intro he; exact hc (by simpa [he] using h₂)
  refine ⟨ha,hb,hc,?_,?_⟩
  · apply (eq_div_iff ha).mpr
    exact eq_neg_of_add_eq_zero_left h₁
  · apply (eq_div_iff hb).mpr
    exact eq_neg_of_add_eq_zero_left h₂

#print axioms pivotRows_local_choices
#print axioms quadratic_bad_pair

/-- If each obstacle identifies one forbidden grid point, a grid with
more than one point per row left on average has a two-choice row. -/
theorem grid_two_choices {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (L : Finset X) (U : Finset Y) (bad : Finset (X × Y))
    (hbad : ∀ p ∈ bad, p.1 ∈ L)
    (hsize : bad.card < L.card * (U.card-1)) :
    ∃ x ∈ L, ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ (x,u) ∉ bad ∧ (x,v) ∉ bad := by
  classical
  let good := fun x : X => U.filter (fun u => (x,u) ∉ bad)
  have h : ∃ x ∈ L, 1 < (good x).card := by
    by_contra! hh
    have hlow (x : X) (hx : x ∈ L) :
        U.card-1 ≤ (bad.filter (fun p => p.1=x)).card := by
      have hf : (U \ good x).card = U.card - (good x).card :=
        Finset.card_sdiff (Finset.filter_subset _ _)
      have hg : (U \ good x).card ≤ (bad.filter (fun p => p.1=x)).card := by
        apply Finset.card_le_card_of_injOn (fun u => (x,u))
        · intro u hu
          simp only [Finset.mem_sdiff,good,Finset.mem_filter,not_and,not_not] at hu
          exact Finset.mem_filter.mpr ⟨hu.2 hu.1,rfl⟩
        · intro u _ v _ h
          exact congrArg Prod.snd h
      have H := hh x hx
      omega
    have hb := Finset.card_eq_sum_card_fiberwise (s := bad) (t := L)
      (f := Prod.fst) hbad
    have hSum := Finset.sum_le_sum (s:=L) hlow
    simp only [Finset.sum_const,nsmul_eq_mul] at hSum
    rw [← hb] at hSum
    exact (not_le_of_gt hsize) hSum
  obtain ⟨x,hx,hx'⟩ := h
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hx'
  obtain ⟨hU,hU'⟩ := Finset.mem_filter.mp hu
  obtain ⟨hV,hV'⟩ := Finset.mem_filter.mp hv
  exact ⟨x,hx,u,hU,v,hV,huv,hU',hV'⟩

#print axioms grid_two_choices

/-- Avoid all nonzero circuit witnesses with one lambda and at least two
admissible pivot weights, once the number of witnesses meets the grid bound. -/
theorem quadratic_avoid {E : Type*} [DecidableEq E] [Fintype F]
    (S : Finset E) (z : E → F × F × F)
    (hsize : S.card < (Fintype.card F - 1) * (Fintype.card F - 2))
    (theta : K)
    (hLin : ∀ x y : F, algebraMap F K x + algebraMap F K y * theta = 0 → x = 0 ∧ y = 0) :
    ∃ lam u v : F, lam ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      (∀ e ∈ S, z e ≠ (0,0,0) → ∀ t : F, (t=u ∨ t=v) →
          algebraMap F K (t*(z e).1+(z e).2.2) +
            algebraMap F K (lam*(z e).2.1+(z e).2.2) * theta ≠ 0) := by
  classical
  let U : Finset F := Finset.univ.erase 0
  let f : E → F × F := fun e => (-(z e).2.2/(z e).2.1,-(z e).2.2/(z e).1)
  let B := (S.image f).filter (fun p => p.1 ∈ U)
  have hb (p : F × F) (hp : p ∈ B) : p.1 ∈ U := (Finset.mem_filter.mp hp).2
  have hU : U.card = Fintype.card F-1 := by simp [U]
  have hc : B.card < U.card * (U.card-1) := by
    have hB := (Finset.card_filter_le (s := S.image f)
      (p := fun p => p.1 ∈ U)).trans Finset.card_image_le
    rw [hU, Nat.sub_sub]
    exact hB.trans_lt hsize
  obtain ⟨lam,hl,u,hu,v,hv,huv,hbu,hbv⟩ := grid_two_choices U U B hb hc
  have hl0 : lam ≠ 0 := (Finset.mem_erase.mp hl).1
  have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
  have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
  refine ⟨lam,u,v,hl0,hu0,hv0,huv,?_⟩
  intro e he he0 t ht hzero
  have hf0 : (z e).1 ≠ 0 ∨ (z e).2.1 ≠ 0 ∨ (z e).2.2 ≠ 0 := by
    by_contra! hh
    exact he0 (Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2))
  have ht0 : t ≠ 0 := by rcases ht with rfl|rfl <;> assumption
  obtain ⟨_,_,_,htf,hlf⟩ := quadratic_bad_pair theta hLin _ _ _ _ _
    ht0 hl0 hf0 hzero
  have hMem : (lam,t) ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,he,?_⟩,hl⟩
    exact Prod.ext hlf.symm htf.symm
  rcases ht with rfl|rfl
  · exact hbu hMem
  · exact hbv hMem

#print axioms quadratic_avoid

theorem theta_separates (theta : K) (hn : theta ∉ Set.range (algebraMap F K)) :
    ∀ x y : F, algebraMap F K x + algebraMap F K y * theta = 0 → x = 0 ∧ y = 0 := by
  intro x y h
  by_cases hy : y = 0
  · refine ⟨?_,hy⟩
    apply (algebraMap F K).injective
    simpa [hy] using h
  · exfalso
    apply hn
    refine ⟨-x/y,?_⟩
    rw [map_div₀,map_neg,div_eq_iff (fun he => hy ((algebraMap F K).injective (by simpa using he)))]
    rw [mul_comm]
    apply Eq.symm
    exact eq_neg_of_add_eq_zero_right h

#print axioms theta_separates
end PrescribedRS
