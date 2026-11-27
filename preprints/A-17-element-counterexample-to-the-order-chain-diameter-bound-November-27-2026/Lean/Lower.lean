import Core
namespace StanleyGraph
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 0
def leftOf (j : Fin 7) (x : Band) : Prop := index x<j.val
instance (j : Fin 7) (x : Band) : Decidable (leftOf j x) := by unfold leftOf; infer_instance
theorem crossing : ∀ (j : Fin 7) (x y : Band), leftOf j x → ¬leftOf j y → adj x y →
    (x≤middle j ∧ middle j≤y) ∨ (y≤middle j ∧ middle j≤x) := by decide
theorem middle_index (j : Fin 7) : index (middle j)=j.val := by
  unfold index middle
  simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
theorem mid_mem {S T : Set Band} (hS : ideal S) (hT : ideal T)
    {x y z : Band} (hxy : x≤y) (hyz : y≤z) (hx : x∈T\S) (hz : z∈T\S) : y∈T\S :=
  ⟨hT hyz hz.1,fun h => hx.2 (hS hxy h)⟩
theorem interval_mem {S T : Set Band} (hS : ideal S) (hT : ideal T) (hST : S⊆T)
    (hc : connected (difference S T)) {i j k : Fin 7} (hij : i≤j) (hjk : j≤k)
    (hi : middle i∈T\S) (hk : middle k∈T\S) : middle j∈T\S := by
  classical
  by_cases hei : i=j
  · exact hei ▸ hi
  have hi' : leftOf j (middle i) := by
    unfold leftOf
    rw [middle_index]
    exact lt_of_le_of_ne hij (fun h => hei (Fin.ext h))
  have hk' : ¬leftOf j (middle k) := by
    unfold leftOf
    rw [middle_index]
    exact not_lt_of_ge hjk
  have he : difference S T=T\S := by
    ext p
    exact ⟨fun h => h.elim (fun ha => False.elim (ha.2 (hST ha.1))) id,Or.inr⟩
  rw [he] at hc
  by_contra hn
  have H {x y} (hp : Relation.ReflTransGen (localAdj (T\S)) x y) :
      leftOf j x → leftOf j y := by
    induction hp with
    | refl => exact id
    | tail _ e ih =>
      intro hx
      by_contra hy
      rcases crossing j _ _ (ih hx) hy e.2.2 with h|h
      · exact hn (mid_mem hS hT h.1 h.2 e.1 e.2.1)
      · exact hn (mid_mem hS hT h.1 h.2 e.2.1 e.1)
  exact hk' (H (hc.2 _ hi _ hk) hi')
def parityWeight (i : Fin 7) : Int := if i.val%2=0 then 1 else -1
noncomputable def potential (S : Set Band) : Int := by
  classical
  exact ∑ i : Fin 7, if middle i∈S then parityWeight i else 0
theorem alternating_interval : ∀ l r : Fin 7,
    -1 ≤ (∑ j : Fin 7, if l≤j ∧ j≤r then parityWeight j else 0) ∧
    (∑ j : Fin 7, if l≤j ∧ j≤r then parityWeight j else 0) ≤ 1 := by decide
theorem potential_alt {S T : Set Band} (e : orderEdge S T) (hst : S⊆T) :
    -1 ≤ potential T-potential S ∧ potential T-potential S≤1 := by
  classical
  let U := (Finset.univ : Finset (Fin 7)).filter (fun i => middle i∈T\S)
  have hh : potential T-potential S = ∑ i, if middle i∈T\S then parityWeight i else 0 := by
    unfold potential
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hu : middle j∈S
    · simp [hu,hst hu]
    · by_cases ht : middle j∈T <;> simp [hu,ht]
  rw [hh]
  by_cases hn : U.Nonempty
  · let l := U.min' hn
    let r := U.max' hn
    have hl := Finset.min'_mem U hn
    have hr := Finset.max'_mem U hn
    have hU (j : Fin 7) : middle j∈T\S ↔ l≤j ∧ j≤r := by
      constructor
      · intro hj
        have hj' : j∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
        exact ⟨Finset.min'_le _ _ hj',Finset.le_max' _ _ hj'⟩
      · intro hj
        exact interval_mem e.1 e.2.1 hst e.2.2.2 hj.1 hj.2 (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2
    simp only [hU]
    exact alternating_interval l r
  · have hU (j : Fin 7) : middle j∉T\S := fun h => hn ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    simp [hU]
theorem potential_edge {S T : Set Band} (he : orderEdge S T) : potential T-potential S≤1 := by
  rcases he.2.2.1 with h|h
  · exact (potential_alt he h).2
  · have := (potential_alt (orderSymm he) h).1
    omega
def oddLow (p : Band) : Prop := level p=0 ∨ (level p=1 ∧ index p%2=1)
def evenLow (p : Band) : Prop := level p=0 ∨ (level p=1 ∧ index p%2=0)
instance (x : Band) : Decidable (oddLow x) := by unfold oddLow; infer_instance
instance (x : Band) : Decidable (evenLow x) := by unfold evenLow; infer_instance
theorem odd_ideal : ideal (setOf oddLow) := by
  have h : ∀ x y : Band, x≤y → oddLow y → oddLow x := by decide
  exact fun _ _ => h _ _
theorem even_ideal : ideal (setOf evenLow) := by
  have h : ∀ x y : Band, x≤y → evenLow y → evenLow x := by decide
  exact fun _ _ => h _ _
theorem odd_potential : potential (setOf oddLow) = -3 := by
  have hsum : (∑ i : Fin 7, if oddLow (middle i) then parityWeight i else 0) = -3 := by decide
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : oddLow (middle i) <;> simp [h]
theorem even_potential : potential (setOf evenLow) = 4 := by
  have hsum : (∑ i : Fin 7, if evenLow (middle i) then parityWeight i else 0) = 4 := by decide
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : evenLow (middle i) <;> simp [h]
theorem walk_potential {n s t} (w : Walk orderEdge n s t) : potential t-potential s ≤ (n : Int) := by
  induction w with
  | nil => simp
  | step e _ ih => have hh := potential_edge e; omega
theorem order_lower {n} (w : Walk orderEdge n (setOf oddLow) (setOf evenLow)) : 7≤n := by
  have hp := walk_potential w
  rw [odd_potential,even_potential] at hp
  omega
#print axioms order_lower
end StanleyGraph
