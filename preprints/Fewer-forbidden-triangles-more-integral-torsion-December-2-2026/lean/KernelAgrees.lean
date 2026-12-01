import DiagonalCoordinates

noncomputable section
namespace TriangleLocal

def reduced (u : Chain) : Prop :=
  (u.map Prod.fst).Nodup ∧ ∀ a∈u,a.2≠0

theorem id_of_addTerm (a : ℕ×ℤ) (u : Chain) :
    ((addTerm a u).map Prod.fst).toFinset ⊆ (u.map Prod.fst).toFinset ∪ {a.1} := by
  induction u with
  | nil =>
    by_cases h : a.2=0 <;> simp [addTerm,h]
  | cons b u ih =>
    cases a with
    | mk i k =>
      cases b with
      | mk j l =>
        by_cases h : i=j
        · subst j
          by_cases h₀ : k+l=0
          · simp [addTerm,h₀,Finset.subset_iff] <;> aesop
          · simp [addTerm,h₀,Finset.subset_iff] <;> aesop
        · simp only [addTerm,h,if_false,List.map_cons,List.toFinset_cons]
          intro r hr
          rcases Finset.mem_insert.mp hr with rfl|hr
          · exact Finset.mem_union_left _ (Finset.mem_insert_self ..)
          · rcases Finset.mem_union.mp (ih hr) with he|he
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem he)
            · exact Finset.mem_union_right _ he

theorem reduced_addTerm (a : ℕ×ℤ) (u : Chain) (h : reduced u) :
    reduced (addTerm a u) := by
  induction u with
  | nil =>
    by_cases e : a.2=0 <;> simp [addTerm,e,reduced]
  | cons b u ih =>
    cases a with
    | mk i k =>
      cases b with
      | mk j l =>
        have hn := (List.nodup_cons.mp h.1)
        have ht : reduced u := ⟨hn.2,fun a aH=>h.2 _ (by simp [aH])⟩
        by_cases e : i=j
        · subst j
          by_cases e' : k+l=0
          · simpa [addTerm,e'] using ht
          · refine ⟨?_,?_⟩
            · simpa only [addTerm,if_pos rfl,e',if_false,List.map_cons] using h.1
            · intro a ha
              have ha' : a ∈ (i,k+l)::u := by simpa [addTerm,e'] using ha
              rcases List.mem_cons.mp ha' with he|ha
              · rw [he]
                exact e'
              · exact ht.2 _ ha
        · have hr := ih ht
          simp only [addTerm,e,if_false]
          refine ⟨List.nodup_cons.mpr ⟨?_,hr.1⟩,?_⟩
          · intro hc
            have hm := id_of_addTerm (i,k) u (List.mem_toFinset.mpr hc)
            rcases Finset.mem_union.mp hm with hl|hl
            · exact hn.1 (List.mem_toFinset.mp hl)
            · exact e (Finset.mem_singleton.mp hl).symm
          · intro a ha
            rcases List.mem_cons.mp ha with rfl|ha
            · exact h.2 _ (by simp)
            · exact hr.2 _ ha

theorem reduced_norm (u : Chain) : reduced (norm u) := by
  induction u with
  | nil => simp [norm,reduced]
  | cons a u ih =>
    cases a
    exact reduced_addTerm _ _ ih

theorem reduced_zero {u : Chain} (hu : reduced u) (hz : lin u=0) : u=[] := by
  cases u with
  | nil => rfl
  | cons x u =>
    obtain ⟨i,k⟩ := x
    have hne : i∉u.map Prod.fst := (List.nodup_cons.mp hu.1).1
    have hs : lin u ∈ TriangleCertified.chains (u.map Prod.fst) :=
      ⟨u,fun p hp => List.mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩
    have hi := (TriangleCertified.chain_zeros _ _).mp hs _ hne
    have he := DFunLike.congr_fun hz i
    simp only [lin,Finsupp.add_apply,Finsupp.single_eq_same,hi,add_zero,Finsupp.zero_apply] at he
    exact False.elim (hu.2 (i,k) (by simp) he)

theorem agrees_of_lin {u v : Chain} (h : lin u=lin v) : agrees u v := by
  apply reduced_zero (reduced_norm _)
  rw [lin_norm,lin_append,lin_scale,neg_one_zsmul,h,add_neg_cancel]

end TriangleLocal
