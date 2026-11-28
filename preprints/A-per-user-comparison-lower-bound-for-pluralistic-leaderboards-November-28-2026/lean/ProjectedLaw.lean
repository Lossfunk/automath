import Discovery
import Kernel

noncomputable section
open scoped BigOperators Polynomial
namespace Leaderboard

theorem row_restricted_law_eq (μ : ℝ[X] →ₗ[ℝ] ℝ) {n s : ℕ} (hs : s ≤ n)
    (e : Fin (s+1) ↪ Fin (n+1)) (b : Fin (s+1))
    (hm : ∀ j ≤ s, rankWeight μ s j = 1 / ((s:ℝ)+1))
    (g : Equiv.Perm (Fin (n+1)) → ℝ)
    (hg : ∀ p q, (∀ x y, p (e x) < p (e y) ↔ q (e x) < q (e y)) → g p = g q) :
    (∑ p, rowMass μ n (e b) p * g p) =
      ∑ p, rowMass uniformWeight n (e b) p * g p := by
  classical
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hs
  let f := restrictRow s t e
  let g' (u : Equiv.Perm (Fin (s+1))) : ℝ :=
    if h : ∃ p, f p = u then g (Classical.choose h) else 0
  have he (p : Equiv.Perm (Fin (s+t+1))) : g' (f p) = g p := by
    have h : ∃ q, f q = f p := ⟨p,rfl⟩
    change dite _ _ _ = _
    rw [dif_pos h]
    apply hg
    intro x y
    rw [restrictRow_order s t e, restrictRow_order s t e]
    change f (Classical.choose h) x < f (Classical.choose h) y ↔ f p x < f p y
    rw [Classical.choose_spec h]
  simp_rw [← he]
  change (∑ p, rowMass μ (s+t) (e b) p * g' (restrictRow s t e p)) =
      ∑ p, rowMass uniformWeight (s+t) (e b) p * g' (restrictRow s t e p)
  rw [restrictRow_pushforward, restrictRow_pushforward]
  apply Finset.sum_congr rfl
  intro p _
  have hb := Nat.lt_succ_iff.mp (p b).isLt
  rw [rowMass, rowMass, hm _ hb, uniformWeight_rank _ _ hb]

theorem row_set_law_eq (μ : ℝ[X] →ₗ[ℝ] ℝ) {n : ℕ}
    (T : Finset (Fin (n+1))) (a : Fin (n+1)) (ha : a ∈ T)
    (hm : ∀ j ≤ T.card-1, rankWeight μ (T.card-1) j = 1 / (((T.card-1:ℕ):ℝ)+1))
    (g : Equiv.Perm (Fin (n+1)) → ℝ)
    (hg : ∀ p q, (∀ x ∈ T, ∀ y ∈ T, p x < p y ↔ q x < q y) → g p = g q) :
    (∑ p, rowMass μ n a p * g p) = ∑ p, rowMass uniformWeight n a p * g p := by
  classical
  have hp : 0 < T.card := Finset.card_pos.mpr ⟨a,ha⟩
  have hc : (T.card-1)+1 = T.card := by omega
  have hT : T.card ≤ n+1 := by simpa using Finset.card_le_univ T
  let E : Fin ((T.card-1)+1) ≃ {x // x ∈ T} :=
    (Fin.castOrderIso (hc.trans (Fintype.card_coe T).symm)).toEquiv.trans (Fintype.equivFin _).symm 
  let e : Fin ((T.card-1)+1) ↪ Fin (n+1) :=
    E.toEmbedding.trans (Function.Embedding.subtype _)
  let b := E.symm ⟨a,ha⟩
  have hb : e b = a := by simp [e,b]
  rw [← hb]
  apply row_restricted_law_eq μ (show T.card-1 ≤ n by omega) e b hm g
  intro p q h
  apply hg
  intro x hx y hy
  have hex : e (E.symm ⟨x,hx⟩) = x := by simp [e]
  have hey : e (E.symm ⟨y,hy⟩) = y := by simp [e]
  simpa only [hex,hey] using h (E.symm ⟨x,hx⟩) (E.symm ⟨y,hy⟩)


def leak {n : ℕ} (T : Finset (Fin (n+1))) (a : Fin (n+1)) (d : ℕ)
    (f : Fin (n+1) → Bool) :=
  f a = true ∧ d ≤ (T.filter fun x => f x = true).card

theorem markedScore_compare_of_upper {n : ℕ} (f : Fin (n+1) → Bool)
    (p q l : Equiv.Perm (Fin (n+1))) (a b : Fin (n+1))
    (h : f a = true → f b = true → (p a < p b ↔ q a < q b)) :
    markedScore (f,p,l) a < markedScore (f,p,l) b ↔
      markedScore (f,q,l) a < markedScore (f,q,l) b := by
  have hla := (l a).isLt
  have hlb := (l b).isLt
  cases ha : f a <;> cases hb : f b <;> simp [markedScore,ha,hb]
  · omega
  · omega
  · exact h ha hb

theorem marked_good_event {n s : ℕ} (L : ℝ) (μ : ℝ[X] →ₗ[ℝ] ℝ)
    (a : Fin (n+1)) (T : Finset (Fin (n+1))) (ha : a ∉ T)
    (hm : ∀ k j, k ≤ s → j ≤ k → rankWeight μ k j = 1 / ((k:ℝ)+1))
    (E : BallotData n → Prop)
    (hE : ∀ v w, (∀ x ∈ insert a T, ∀ y ∈ insert a T,
      markedScore v x < markedScore v y ↔ markedScore w x < markedScore w y) → (E v ↔ E w)) :
    eventMass (markedWeight L μ n a) (fun v => ¬ leak T a (s+1) v.1 ∧ E v) =
    eventMass (markedWeight L uniformWeight n a) (fun v => ¬ leak T a (s+1) v.1 ∧ E v) := by
  classical
  unfold eventMass
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hbad : leak T a (s+1) f
  · simp [hbad]
  · simp only [markedWeight, hbad, not_false_eq_true, true_and]
    by_cases hfa : f a = true
    · simp only [hfa, if_true]
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro l _
      let g (p : Equiv.Perm (Fin (n+1))) : ℝ :=
        if E (f,p,l) then flagWeight L f * rowMass uniformWeight n a l else 0
      have hfilt : (insert a T).filter (fun x => f x = true) =
          insert a (T.filter fun x => f x = true) := by
        ext x; by_cases hx : x = a <;> simp [hx, hfa]
      let S := (insert a T).filter (fun x => f x = true)
      have hS : a ∈ S := by simp [S,hfa]
      have hsmall : S.card-1 ≤ s := by
        have hN : ¬ s+1 ≤ (T.filter fun x => f x = true).card := by simpa [leak,hfa] using hbad
        have hn : a ∉ T.filter (fun x => f x = true) := fun h => ha (Finset.mem_filter.mp h).1
        simp only [S, hfilt, Finset.card_insert_of_not_mem hn, Nat.add_sub_cancel]
        omega
      have heg := row_set_law_eq μ S a hS (fun j hj => hm _ j hsmall hj) g (by
        intro p q h
        have hEq : E (f,p,l) ↔ E (f,q,l) := by
          apply hE
          intro x hx y hy
          apply markedScore_compare_of_upper
          intro hfx hfy
          exact h x (Finset.mem_filter.mpr ⟨hx,hfx⟩) y (Finset.mem_filter.mpr ⟨hy,hfy⟩)
        simp only [g,hEq])
      convert heg using 1 <;> apply Finset.sum_congr rfl <;> intro p _ <;>
        dsimp only [g] <;> split_ifs <;> ring
    · simp [hfa]

end Leaderboard
#print axioms Leaderboard.row_set_law_eq
#print axioms Leaderboard.marked_good_event
