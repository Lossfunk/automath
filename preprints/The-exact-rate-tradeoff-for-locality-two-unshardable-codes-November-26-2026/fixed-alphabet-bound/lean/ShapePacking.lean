import Balls

open Finset
open scoped BigOperators
namespace Unshardable
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V]
variable [DecidableEq A] [DecidableEq M] [DecidableEq V]

abbrev ShapeData (P : Finset (Finset V)) (c : V→A) :=
  Σ S : P, (v : S.val) → {a : A // a≠c v.val}

def shapeVolume (q : ℕ) (P : Finset (Finset V)) : ℕ :=
  ∑ S∈P,(q-1)^S.card

def shapeChange (P : Finset (Finset V)) (c : V→A) (a : ShapeData P c) (i : V) : A :=
  if h : i∈a.1.val then (a.2 ⟨i,h⟩).val else c i

lemma shape_diff (P : Finset (Finset V)) (c : V→A) (a : ShapeData P c) :
    diffSet (shapeChange P c a) c=a.1.val := by
  ext i
  by_cases h : i∈a.1.val
  · simp [diffSet,shapeChange,h,(a.2 ⟨i,h⟩).property]
  · simp [diffSet,shapeChange,h]

lemma shape_injective (P : Finset (Finset V)) (c : V→A) :
    Function.Injective (shapeChange P c) := by
  intro x y h
  obtain ⟨S,a⟩ := x
  obtain ⟨T,b⟩ := y
  have he : S=T := Subtype.ext (by
    rw [← shape_diff P c (⟨S,a⟩ : ShapeData P c),
      ← shape_diff P c (⟨T,b⟩ : ShapeData P c),h])
  subst T
  congr
  funext i
  apply Subtype.ext
  have hh := congrFun h i.val
  simpa only [shapeChange,dif_pos i.property] using hh

lemma shape_card (P : Finset (Finset V)) (c : V→A) :
    Fintype.card (ShapeData P c)=shapeVolume (Fintype.card A) P := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_pi,card_exclude,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
  exact Finset.sum_attach P (fun S => (Fintype.card A-1)^S.card)

/-- Pack changes from any common family whose pairs jointly hit fewer than
s selected recovery sets. A recovery set hit twice is charged only once. -/
theorem recovery_shape_packing (C : (M→A) → V→A) (D : M→Finset V)
    (hA : 1<Fintype.card A) (hD : ∀ i, Determines C (D i) i)
    (s : ℕ) (hS : GapAt C s) (P : Finset (Finset V))
    (hP : ∀ S∈P, ∀ T∈P, ((S∪T).biUnion (incidence D)).card<s) :
    shapeVolume (Fintype.card A) P ≤ (Fintype.card A)^(Fintype.card V-Fintype.card M) := by
  classical
  let q := Fintype.card A
  let k := Fintype.card M
  let n := Fintype.card V
  let f : (Σ x : M→A, ShapeData P (C x)) → V→A := fun z => shapeChange P (C z.1) z.2
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨a,u⟩ := x
    obtain ⟨b,v⟩ := y
    by_cases hab : a=b
    · subst b
      have hh : u=v := shape_injective P (C a) he
      subst v; rfl
    · exfalso
      have hlo := gap_gives_coverage_distance C D hD s hS a b hab
      have hdiff : diffSet (C a) (C b) ⊆ u.1.val∪v.1.val := by
        intro j hj
        by_cases hu : j∈u.1.val
        · exact Finset.mem_union.mpr (Or.inl hu)
        · by_cases hv : j∈v.1.val
          · exact Finset.mem_union.mpr (Or.inr hv)
          · have hne := (Finset.mem_filter.mp hj).2
            apply (hne _).elim
            have hh := congrFun he j
            simpa [f,shapeChange,hu,hv] using hh
      have hle : (diffSet (C a) (C b)).biUnion (incidence D) ⊆
          (u.1.val∪v.1.val).biUnion (incidence D) := by
        intro i hi
        obtain ⟨j,hj,hb⟩ := Finset.mem_biUnion.mp hi
        exact Finset.mem_biUnion.mpr ⟨j,hdiff hj,hb⟩
      exact (not_lt_of_ge (hlo.trans (Finset.card_le_card hle)))
        (hP u.1.val u.1.property v.1.val v.1.property)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma] at hcard
  change (∑ x : M→A, Fintype.card (ShapeData P (C x))) ≤ _ at hcard
  simp only [shape_card,Finset.sum_const,Finset.card_univ,Fintype.card_fun,smul_eq_mul] at hcard
  change q^k*shapeVolume q P ≤ q^n at hcard
  have hdim : k≤n := by
    have h := Fintype.card_le_of_injective C (local_injective C D hD)
    simp only [Fintype.card_fun] at h
    by_cases hc : k≤n
    · exact hc
    · exact ((not_lt_of_ge h) (Nat.pow_lt_pow_right hA (Nat.lt_of_not_ge hc))).elim
  have hqp : 0<q^k := Nat.pow_pos (by dsimp [q]; omega)
  have hq : q^n=q^k*q^(n-k) := by rw [← pow_add,Nat.add_sub_of_le hdim]
  rw [hq] at hcard
  exact Nat.le_of_mul_le_mul_left hcard hqp

#print axioms recovery_shape_packing
end Unshardable
