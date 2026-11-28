import Discovery

noncomputable section
namespace Leaderboard
open QueryTree

variable {I : Type*} [DecidableEq I] {n : ℕ}

def perUser (p : List (RankQuery I n × Bool)) (i : I) : ℕ :=
  (p.filter fun z => decide (z.1.1 = i)).length

theorem touch_length_le (l : List (Fin (n+1))) (a : Fin (n+1)) :
    (touch l a).length ≤ l.length+1 := by
  by_cases h : a ∈ l <;> simp [touch,h]

theorem seen_length_le (l : I → List (Fin (n+1))) (p : List (RankQuery I n × Bool)) (i : I) :
    (seen l p i).length ≤ (l i).length + 2*perUser p i := by
  induction p generalizing l with
  | nil => simp [seen,perUser]
  | cons z p ih =>
    have h := ih (observe l z.1)
    simp only [seen] at *
    by_cases hzi : z.1.1 = i
    · have hh : (observe l z.1 i).length ≤ (l i).length+2 := by
        simp only [observe, hzi, if_true]
        have h₁ := touch_length_le (l i) z.1.2.1
        have h₂ := touch_length_le (touch (l i) z.1.2.1) z.1.2.2
        subst i
        omega
      simp [perUser,hzi]
      dsimp only [perUser] at h
      omega
    · have hii : i ≠ z.1.1 := Ne.symm hzi
      simp [perUser,hzi]
      simpa [observe,hii,perUser] using h

theorem seen_contains (l : I → List (Fin (n+1))) (p : List (RankQuery I n × Bool))
    (z : RankQuery I n × Bool) (hz : z ∈ p) :
    z.1.2.1 ∈ seen l p z.1.1 ∧ z.1.2.2 ∈ seen l p z.1.1 := by
  induction p generalizing l with
  | nil => simp at hz
  | cons b p ih =>
    rcases List.mem_cons.mp hz with he | hm
    · subst b
      exact ⟨(seen_prefix (observe l z.1) p _).subset (observe_left l z.1),
        (seen_prefix (observe l z.1) p _).subset (observe_right l z.1)⟩
    · exact ih (observe l b.1) hm

theorem recodePath_slot_bound (a : I → Fin (n+1))
    (p : List (RankQuery I n × Bool)) (r : ℕ)
    (h : ∀ i, perUser p i ≤ r) (z : RankQuery I n × Bool)
    (hz : z ∈ recodePath (discover a) [] p) :
    z.1.2.1.val ≤ 2*r ∧ z.1.2.2.val ≤ 2*r := by
  rw [discover_path, List.nil_append] at hz
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hl,hr⟩ := seen_contains (fun i => [a i]) p b hb
  have hlen := seen_length_le (fun i => [a i]) p b.1.1
  simp only [List.length_singleton] at hlen
  have hh := h b.1.1
  simp only [remap, permutationAt, listPerm_at _ hl, listPerm_at _ hr,
    slot_val (seen_nodup _ _ (fun _ => by simp) _) hl,
    slot_val (seen_nodup _ _ (fun _ => by simp) _) hr]
  have hi := List.idxOf_lt_length_iff.mpr hl
  have hj := List.idxOf_lt_length_iff.mpr hr
  omega

end Leaderboard
#print axioms Leaderboard.recodePath_slot_bound
