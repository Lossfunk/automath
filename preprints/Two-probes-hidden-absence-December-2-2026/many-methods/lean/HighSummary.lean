import HighExact

namespace HiddenAtom.Many.High
noncomputable section

theorem root_unique (H e x y : ℝ) (hh : 1≤H) (he1 : e≤1)
    (hx : x≤e/2) (hy : y≤e/2) (px : poly H e x=0) (py : poly H e y=0) : x=y := by
  have hd := denominator_pos H e x hh he1 hx px
  have he := denominator_pos H e y hh he1 hy py
  have factor : poly H e x - poly H e y = (x-y)*((2*H-1)*(x+y)-(2*H-e)) := by unfold poly; ring
  have hi : (2*H-1)*(x+y)-(2*H-e) < 0 := by linarith
  rw [px,py,sub_self] at factor
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor.symm).resolve_right hi.ne)

theorem even_exact (h : ℕ) (e : ℝ) (he : 0<e) (he1 : e≤1) :
    (e≤evenCount h/(evenCount h+1) ∧ Sharp (EvenMethods h) e (limitWidth (evenCount h) e)) ∨
    (evenCount h/(evenCount h+1)<e ∧
      ∃ x ∈ Set.Icc 0 (e/2), poly ((h:ℝ)+1) e x=0 ∧
        Sharp (EvenMethods h) e (width (evenCount h) e ((h:ℝ)+1+x))) := by
  rcases le_or_gt e (evenCount h/(evenCount h+1)) with hl|hr
  · exact Or.inl ⟨hl,even_low_sharp h e he he1 hl⟩
  · exact Or.inr ⟨hr,even_high_exists h e he he1 hr.le⟩

theorem even_certainty_exact (h : ℕ) :
    Sharp (EvenMethods h) 1 ((h:ℝ)/((h:ℝ)+2)) := by
  have hx : poly ((h:ℝ)+1) 1 0=0 := by simp [poly]
  have H := even_high_sharp h 1 0 (by norm_num) le_rfl le_rfl (by norm_num) hx
  have heq : width (evenCount h) 1 ((h:ℝ)+1+0) = (h:ℝ)/((h:ℝ)+2) := by
    have hn : 0≤(h:ℝ) := Nat.cast_nonneg h
    have hp : (h:ℝ)+2≠0 := by linarith
    have hd : 0<1*evenCount h+gap (evenCount h) 1 ((h:ℝ)+1+0) := by
      unfold evenCount gap
      have a : 0≤((h:ℝ)+1+0-1) := by linarith
      have b : 0≤2*((h:ℝ)+1)-((h:ℝ)+1+0) := by linarith
      exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg a b)
    unfold width
    apply (div_eq_div_iff hd.ne' hp).mpr
    unfold gap evenCount
    ring
  rwa [heq] at H

#print axioms root_unique
#print axioms even_exact
#print axioms even_certainty_exact
end
end HiddenAtom.Many.High
