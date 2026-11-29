import Locked

namespace PolyPhase
open scoped BigOperators

variable {V C : Type} {n : ℕ}

lemma orig_left_incidence (F : Formula V C n) (e : LockEdge V n) (l : Left V C n) :
    lockLeft F e = .inl l ↔ ∃ g, e = leftCopy g ∧ g.left F = l := by
  constructor
  · intro h
    cases e with
    | inl g => exact ⟨g,rfl,Sum.inl.inj h⟩
    | inr g => rcases g with ⟨b,v,i⟩; simp [lockLeft] at h
  · rintro ⟨g,rfl,h⟩
    simp [left_lift,h]

lemma orig_right_incidence (e : LockEdge V n) (r : Right V n) :
    lockRight e = .inl r ↔ ∃ g, e = rightCopy g ∧ g.right = r := by
  constructor
  · intro h
    cases e with
    | inl g =>
      cases g with
      | short v i => simp [lockRight] at h
      | signal v i => exact ⟨.signal v i,rfl,Sum.inl.inj h⟩
      | outbound v i => exact ⟨.outbound v i,rfl,Sum.inl.inj h⟩
      | pad v i => exact ⟨.pad v i,rfl,Sum.inl.inj h⟩
      | start v => exact ⟨.start v,rfl,Sum.inl.inj h⟩
    | inr g =>
      rcases g with ⟨b,v,i⟩
      cases b
      · simp [lockRight] at h
      · exact ⟨.short v i,rfl,Sum.inl.inj h⟩
  · rintro ⟨g,rfl,h⟩
    simp [right_lift,h]

lemma inner_left_incidence (F : Formula V C n) (e : LockEdge V n) (v : V) (i : Fin (n+1)) :
    lockLeft F e = .inr (v,i) ↔
      e = middle v i ∨ e = rightCopy (.short v i) := by
  cases e with
  | inl g => simp [lockLeft,middle,rightCopy]
  | inr g => rcases g with ⟨b,v,i⟩; cases b <;> simp [lockLeft,middle,rightCopy]

lemma inner_right_incidence (e : LockEdge V n) (v : V) (i : Fin (n+1)) :
    lockRight e = .inr (v,i) ↔
      e = middle v i ∨ e = leftCopy (.short v i) := by
  cases e with
  | inl g => cases g <;> simp [lockRight,middle,leftCopy]
  | inr g => rcases g with ⟨b,v,i⟩; cases b <;> simp [lockRight,middle,leftCopy]

def restore (S : Calendar V n) : LockEdge V n → ℕ → Prop
| .inl e => S.value e
| .inr (false,v,i) => fun t => ¬ S.short v i t
| .inr (true,v,i) => S.short v i

lemma restore_left (S : Calendar V n) (e : Edge V n) : restore S (leftCopy e) = S.value e := rfl

lemma restore_right (S : Calendar V n) (e : Edge V n) : restore S (rightCopy e) = S.value e := by
  cases e <;> rfl

lemma complement_meets_two {X : ℕ → Prop} (alt : ∀ t, X (t+1) ↔ ¬ X t) :
    Meets 2 (fun t => ¬ X t) := by
  intro t
  by_cases h : X t
  · exact ⟨1,by decide,fun y => (alt t).mp y h⟩
  · exact ⟨0,by decide,by simpa using h⟩

lemma pair_safe {T : Type} (p : T → ℕ → Prop) {a b e f : T}
    (ab : Apart (p a) (p b)) (he : e = a ∨ e = b) (hf : f = a ∨ f = b) (hn : e ≠ f) :
    Apart (p e) (p f) := by
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  all_goals first | contradiction | assumption | exact ab.symm

theorem locked_calendar {F : Formula V C n} {S : Calendar V n} (h : S.Valid F) :
    LockSchedule F (restore S) := by
  have orig := schedule_of_valid h
  refine ⟨?_,?_⟩
  · intro e
    cases e with
    | inl g => exact orig.1 g
    | inr g =>
      rcases g with ⟨b,v,i⟩
      cases b
      · exact complement_meets_two (every_short_alternates h v i)
      · exact h.short_met v i
  · intro e g ne ht
    rcases ht with hl | hr
    · cases he : lockLeft F e with
      | inl l =>
        rcases (orig_left_incidence F e l).mp he with ⟨a,rfl,al⟩
        rcases (orig_left_incidence F g l).mp (hl.symm.trans he) with ⟨b,rfl,bl⟩
        rw [restore_left,restore_left]
        exact orig.2 _ _ (fun x => ne (congrArg leftCopy x)) (Or.inl (al.trans bl.symm))
      | inr a =>
        rcases a with ⟨v,i⟩
        exact pair_safe (restore S) (a := middle v i) (b := rightCopy (.short v i))
          (fun t h => h.1 h.2) ((inner_left_incidence F e v i).mp he)
          ((inner_left_incidence F g v i).mp (hl.symm.trans he)) ne
    · cases he : lockRight e with
      | inl r =>
        rcases (orig_right_incidence e r).mp he with ⟨a,rfl,ar⟩
        rcases (orig_right_incidence g r).mp (hr.symm.trans he) with ⟨b,rfl,br⟩
        rw [restore_right,restore_right]
        exact orig.2 _ _ (fun x => ne (congrArg rightCopy x)) (Or.inr (ar.trans br.symm))
      | inr a =>
        rcases a with ⟨v,i⟩
        exact pair_safe (restore S) (a := middle v i) (b := leftCopy (.short v i))
          (fun t h => h.1 h.2) ((inner_right_incidence e v i).mp he)
          ((inner_right_incidence g v i).mp (hr.symm.trans he)) ne

theorem locked_four_day {F : Formula V C n} (h : ∃ b, F.Satisfied b) :
    ∃ S, LockSchedule F S ∧ ∀ e t, S e (t+4) ↔ S e t := by
  obtain ⟨_,b⟩ := h
  obtain ⟨S,h,h0,h1,h2,h3,h4⟩ := construct_calendar b
  refine ⟨restore S, locked_calendar h, ?_⟩
  intro e t
  cases e with
  | inl g =>
    cases g
    · exact h0 _ _ _
    · exact h1 _ _ _
    · exact h2 _ _ _
    · exact h3 _ _ _
    · exact h4 _ _
  | inr g =>
    rcases g with ⟨b,v,i⟩
    cases b
    · exact not_congr (h0 v i t)
    · exact h0 v i t

theorem locked_gap_iff_sat (F : Formula V C n) :
    LockBelowSix F ↔ ∃ b, F.Satisfied b := by
  constructor
  · intro h
    exact (schedule_iff_satisfiable F).mp (locks_prevent_odd_gaps F h)
  · intro h
    obtain ⟨S,hs,_⟩ := locked_four_day h
    exact ⟨S,lockDeadline,fun e => ⟨by rw [lockweight_times_deadline]; decide,hs.1 e⟩,hs.2⟩

theorem gap_below_six_vs_four {m : ℕ} (f : Fin m → Fin 4 → V) :
    LockBelowSix (Formula.fromClauses f) ↔
      ∃ b : V → Bool, ∀ c, Balanced (fun j => b (f c j)) :=
  locked_gap_iff_sat _

theorem locked_card [Fintype V] :
    Fintype.card (LockEdge V n) = 6 * (Fintype.card V * (n+1)) + Fintype.card V := by
  rw [Fintype.card_sum, card_edges, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_bool, Fintype.card_fin]
  omega

noncomputable def lockLocalLoad [Fintype V] (s : LockEdge V n → Prop) : ℕ := by
  classical exact ∑ e ∈ Finset.univ.filter s, lockWeight e

lemma orig_load_transfer [Fintype V] {s : LockEdge V n → Prop} {r : Edge V n → Prop}
    (i : Edge V n ↪ LockEdge V n)
    (spec : ∀ e, s e ↔ ∃ g, e = i g ∧ r g)
    (w : ∀ g, lockWeight (i g) = g.loadUnits) : lockLocalLoad s = localLoadUnits r := by
  classical
  have h : Finset.univ.filter s = (Finset.univ.filter r).map i := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and, Finset.mem_map]
    rw [spec]
    exact ⟨fun ⟨g,a,b⟩ => ⟨g,b,a.symm⟩, fun ⟨g,a,b⟩ => ⟨g,b.symm,a⟩⟩
  unfold lockLocalLoad localLoadUnits
  rw [h,Finset.sum_map]
  simp [w]

lemma lock_pair_load [Fintype V] {s : LockEdge V n → Prop} {a b : LockEdge V n}
    (spec : ∀ e, s e ↔ e = a ∨ e = b) (ha : lockWeight a = 2) (hb : lockWeight b = 2) (ne : a ≠ b) :
    lockLocalLoad s = 4 := by
  classical
  have h : Finset.univ.filter s = {a,b} := by
    ext e
    simp [spec]
  rw [lockLocalLoad,h,Finset.sum_insert (by simpa using ne),Finset.sum_singleton,ha,hb]

theorem locked_left_load [Fintype V] (F : Formula V C n) (l : LockLeft V C n) :
    lockLocalLoad (fun e => lockLeft F e = l) ≤ 4 := by
  cases l with
  | inl l =>
    rw [orig_load_transfer ⟨leftCopy,left_lift_inj⟩ (fun e => orig_left_incidence F e l) (fun g => rfl)]
    exact left_load_bound F l
  | inr p =>
    rcases p with ⟨v,i⟩
    rw [lock_pair_load (fun e => inner_left_incidence F e v i) rfl rfl (by simp [middle,rightCopy])]

theorem locked_right_load [Fintype V] (r : LockRight V n) :
    lockLocalLoad (fun e => lockRight e = r) ≤ 4 := by
  cases r with
  | inl r =>
    rw [orig_load_transfer ⟨rightCopy,right_lift_inj⟩ (fun e => orig_right_incidence e r)
      (fun g => by cases g <;> rfl)]
    exact right_load_bound r
  | inr p =>
    rcases p with ⟨v,i⟩
    rw [lock_pair_load (fun e => inner_right_incidence e v i) rfl rfl (by simp [middle,leftCopy])]

#print axioms locked_four_day
#print axioms gap_below_six_vs_four
#print axioms locked_card
#print axioms locked_left_load
#print axioms locked_right_load

end PolyPhase
