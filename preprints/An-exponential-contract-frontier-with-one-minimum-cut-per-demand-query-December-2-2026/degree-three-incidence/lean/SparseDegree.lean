import SparseModel
open scoped BigOperators
namespace BipartiteContracts.Sparse

def incident (a : Action n) (e : Element n) : Prop :=
  a = (endpoints e).1 ∨ a = (endpoints e).2

noncomputable def incidentSet (a : Action n) : Finset (Element n) := by
  classical
  exact Finset.univ.filter (incident a)

def tag (e : Element n) : Fin 3 :=
  match e with
  | .inl _ => 2
  | .inr (.inl _) => 0
  | .inr (.inr w) => if w.2.2 then 2 else 1

theorem tag_inj (a : Action n) {e f : Element n}
    (he : incident a e) (hf : incident a f) (h : tag e = tag f) : e = f := by
  rcases e with v|⟨⟨i,j⟩|⟨v,i,b⟩⟩ <;> rcases f with u|⟨⟨p,q⟩|⟨u,p,c⟩⟩
  · simp [incident, endpoints] at he hf
    rw [he] at hf
    have h := congrArg Prod.fst hf
    exact congrArg Sum.inl h
  · change (2 : Fin 3) = 0 at h
    contradiction
  · cases c
    · change (2 : Fin 3) = 1 at h
      contradiction
    · simp [incident,endpoints,anchor,wirePin,wireSpace] at he hf
      subst a
      simp at hf
      exact (Fin.succ_ne_zero _ hf.2.symm).elim
  · change (0 : Fin 3) = 2 at h
    contradiction
  · simp only [incident,endpoints] at he hf
    rcases he with ha|ha <;> rw [ha] at hf <;>
      rcases hf with hf|hf <;> simp [port] at hf
    · rcases hf with ⟨rfl,rfl⟩; rfl
    · rcases hf with ⟨rfl,rfl⟩; rfl
  · cases c
    · change (0 : Fin 3) = 1 at h; contradiction
    · change (0 : Fin 3) = 2 at h; contradiction
  · cases b
    · change (1 : Fin 3) = 2 at h
      contradiction
    · simp [incident,endpoints,anchor,wirePin,wireSpace] at he hf
      subst a
      simp at he
      exact (Fin.succ_ne_zero _ he.2.symm).elim
  · cases b
    · change (1 : Fin 3) = 0 at h; contradiction
    · change (2 : Fin 3) = 0 at h; contradiction
  · have hw (d : Bool) (h : incident a (.inr (.inr (v,i,d))))
        (k : incident a (.inr (.inr (u,p,d)))) : v=u ∧ i=p := by
      cases d <;>
        simp only [incident,endpoints] at h k <;>
        rcases h with ha|ha <;> rw [ha] at k <;>
        rcases k with k|k <;> simpa [wirePin,wireSpace] using k
    cases b <;> cases c
    · obtain ⟨rfl,rfl⟩ := hw false he hf; rfl
    · change (1 : Fin 3) = 2 at h; contradiction
    · change (2 : Fin 3) = 1 at h; contradiction
    · obtain ⟨rfl,rfl⟩ := hw true he hf; rfl

theorem degree_three (a : Action n) : (incidentSet a).card ≤ 3 := by
  classical
  have h : (incidentSet a).card = ((incidentSet a).image tag).card := by
    symm
    apply Finset.card_image_of_injOn
    intro e he f hf hef
    simp only [incidentSet,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at he hf
    exact tag_inj a he hf hef
  rw [h]
  simpa using Finset.card_le_univ ((incidentSet a).image tag)

theorem count_actions (n : ℕ) : Fintype.card (Action n) = 4*n^2+2*n := by
  simp [Fintype.card_prod,Fintype.card_sum]
  ring

end BipartiteContracts.Sparse
#print axioms BipartiteContracts.Sparse.degree_three
