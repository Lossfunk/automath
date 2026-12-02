import Programme

open Polynomial
namespace Coverage
variable {R : Type*} [CommSemiring R]

def degreeSubmodule (d : ℕ) : Submodule R R[X] where
  carrier := {p | p.natDegree≤d}
  zero_mem' := by simp
  add_mem' := fun hp hq => (natDegree_add_le ..).trans (max_le hp hq)
  smul_mem' := by
    intro c p hp
    change (c • p).natDegree≤d
    rw [Polynomial.smul_eq_C_mul]
    exact (natDegree_C_mul_le ..).trans hp

theorem circuit_intermediate_bound {g : List R[X]} {m : ℕ} (h : Circuit g m) :
    ∀ p∈g, (p:R[X]).natDegree≤2^m := by
  induction h with
  | seed =>
    intro p hp
    simp only [List.mem_cons,List.mem_nil_iff,false_or,or_false] at hp
    rcases hp with rfl|rfl
    · simp
    · exact natDegree_X_le
  | @extend g m hg a b ha hb ih =>
    intro p hp
    have hs : Submodule.span R {q | q∈g} ≤ degreeSubmodule (2^m) :=
      Submodule.span_le.mpr (fun p hp => ih p hp)
    have haa : a.natDegree ≤ 2^m := hs ha
    have hbb : b.natDegree ≤ 2^m := hs hb
    have hm : (p:R[X]).natDegree≤2^m ∨ p=a*b := by
      rcases List.mem_append.mp hp with hl|hr
      · exact Or.inl (ih p hl)
      · exact Or.inr (List.mem_singleton.mp hr)
    rcases hm with h|rfl
    · rw [pow_succ]; omega
    · have hh := (show (a*b).natDegree≤a.natDegree+b.natDegree from natDegree_mul_le).trans
        (add_le_add haa hbb)
      rw [pow_succ]
      omega

theorem output_degree {p : R[X]} {m : ℕ} (h : outputIn p m) : p.natDegree≤2^m := by
  obtain ⟨g,hg,hp⟩ := h
  have hs : Submodule.span R {q | q∈g} ≤ degreeSubmodule (2^m) :=
    Submodule.span_le.mpr (fun p hp => circuit_intermediate_bound hg p hp)
  exact hs hp

theorem output_pad_one {p : R[X]} {m : ℕ} (h : outputIn p m) : outputIn p (m+1) := by
  obtain ⟨g,hg,hp⟩ := h
  refine ⟨g++[0],?_,?_⟩
  · simpa using Circuit.extend hg 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
  · apply Submodule.span_mono _ hp
    exact fun a ha => List.mem_append_left _ ha

theorem output_padding {p : R[X]} {m n : ℕ} (h : m≤n) (hp : outputIn p m) : outputIn p n := by
  induction h with
  | refl => exact hp
  | step _ ih => exact output_pad_one ih

end Coverage
#print axioms Coverage.output_degree
