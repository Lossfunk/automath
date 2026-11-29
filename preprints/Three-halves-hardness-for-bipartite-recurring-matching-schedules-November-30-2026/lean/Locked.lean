import Load

namespace PolyPhase

variable {V C : Type} {n : ℕ}

lemma opposite_pairs {X Y : ℕ → Prop} (hx : Meets 2 X) (hy : Meets 2 Y) (h : Apart X Y) :
    (∀ t, X t ↔ ¬ Y t) ∧ (∀ t, X (t+1) ↔ ¬ X t) ∧ (∀ t, Y (t+1) ↔ ¬ Y t) := by
  have count (t : ℕ) :
      cnt (X t) + cnt (Y t) = 1 ∧
      cnt (X t) + cnt (X (t+1)) = 1 ∧
      cnt (Y t) + cnt (Y (t+1)) = 1 := by
    have x := meets_two X hx t
    have y := meets_two Y hy t
    have a : cnt (X t) + cnt (Y t) ≤ 1 := by
      simpa [cnt_eq_zero.mpr (by simp : ¬ False)] using
        (cnt_three (A := X t) (B := Y t) (C := False) (h t) (by simp) (by simp))
    have b : cnt (X (t+1)) + cnt (Y (t+1)) ≤ 1 := by
      have z := cnt_three (A := X (t+1)) (B := Y (t+1)) (C := False) (h (t+1)) (by simp) (by simp)
      rw [cnt_eq_zero.mpr (by simp : ¬ False), Nat.add_zero] at z
      exact z
    exact ⟨by omega, by omega, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have z := (count t).1
    rw [← cnt_eq_one (P := X t), ← cnt_eq_zero (P := Y t)]
    omega
  · intro t
    have z := (count t).2.1
    rw [← cnt_eq_one (P := X (t+1)), ← cnt_eq_zero (P := X t)]
    omega
  · intro t
    have z := (count t).2.2
    rw [← cnt_eq_one (P := Y (t+1)), ← cnt_eq_zero (P := Y t)]
    omega

lemma locked_long_shift {X Y : ℕ → Prop} (alt : ∀ t, X (t+1) ↔ ¬ X t)
    (disj : Apart X Y) (h : Meets 5 Y) :
    Meets 4 (fun t => Y (t+1)) := by
  intro t
  obtain ⟨j,hj,jy⟩ := h (t+1)
  by_cases lt4 : j < 4
  · exact ⟨j,lt4, by simpa only [Nat.add_right_comm] using jy⟩
  · have j4 : j = 4 := by omega
    subst j
    have y5 : Y (t+5) := by simpa only [Nat.add_assoc, Nat.reduceAdd] using jy
    have p5 := long_phase alt disj (t+5) y5
    obtain ⟨k,hk,ky⟩ := h t
    have hk0 : k ≠ 0 := by
      intro eq; subst k
      have p0 := long_phase alt disj t (by simpa using ky)
      have pp : t % 2 = 0 ↔ (t+5) % 2 = 0 := p0.trans p5.symm
      omega
    refine ⟨k-1, by omega, ?_⟩
    simpa only [show t + (k-1) + 1 = t + k by omega] using ky

abbrev LockEdge (V : Type) (n : ℕ) := Edge V n ⊕ (Bool × V × Fin (n+1))
abbrev Stage (V : Type) (n : ℕ) := V × Fin (n+1)
abbrev LockLeft (V C : Type) (n : ℕ) := Left V C n ⊕ Stage V n
abbrev LockRight (V : Type) (n : ℕ) := Right V n ⊕ Stage V n

def leftCopy (e : Edge V n) : LockEdge V n := .inl e
def rightCopy : Edge V n → LockEdge V n
| .short v i => .inr (true,v,i)
| e => .inl e

def middle (v : V) (i : Fin (n+1)) : LockEdge V n := .inr (false,v,i)

noncomputable def lockLeft (F : Formula V C n) : LockEdge V n → LockLeft V C n
| .inl e => .inl (e.left F)
| .inr (_,v,i) => .inr (v,i)

def lockRight : LockEdge V n → LockRight V n
| .inl (.short v i) => .inr (v,i)
| .inl e => .inl e.right
| .inr (false,v,i) => .inr (v,i)
| .inr (true,v,i) => .inl (.stage v i)

def lockWeight : LockEdge V n → ℕ
| .inl e => e.loadUnits
| .inr _ => 2

def lockDeadline : LockEdge V n → ℕ
| .inl e => e.deadline
| .inr _ => 2

lemma lockweight_times_deadline (e : LockEdge V n) : lockWeight e * lockDeadline e = 4 := by
  cases e with
  | inl e => exact weight_correct e
  | inr e => rfl

lemma left_lift (F : Formula V C n) (e : Edge V n) :
    lockLeft F (leftCopy e) = Sum.inl (e.left F) := rfl

lemma right_lift (e : Edge V n) : lockRight (rightCopy e) = Sum.inl e.right := by cases e <;> rfl

lemma right_lift_inj : Function.Injective (rightCopy (V:=V) (n:=n)) := by
  intro e f h
  cases e <;> cases f <;> simp_all [rightCopy]

lemma left_lift_inj : Function.Injective (leftCopy (V:=V) (n:=n)) := fun _ _ => Sum.inl.inj

lemma locked_endpoints_inj (F : Formula V C n) :
    Function.Injective (fun e : LockEdge V n => (lockLeft F e, lockRight e)) := by
  intro e g h
  have l : lockLeft F e = lockLeft F g := congrArg Prod.fst h
  have r : lockRight e = lockRight g := congrArg Prod.snd h
  cases e with
  | inl e =>
    cases g with
    | inl g =>
      suffices hh : e.right = g.right by
        exact congrArg Sum.inl (endpoints_injective F (Prod.ext (Sum.inl.inj l) hh))
      cases e <;> cases g <;> simp_all [lockRight, Edge.right]
    | inr g => obtain ⟨b,v,i⟩ := g; simp [lockLeft] at l
  | inr e =>
    obtain ⟨b,v,i⟩ := e
    cases g with
    | inl g => simp [lockLeft] at l
    | inr g =>
      obtain ⟨c,w,j⟩ := g
      cases b <;> cases c <;> simp_all [lockLeft, lockRight]

def LockApart (F : Formula V C n) (value : LockEdge V n → ℕ → Prop) : Prop :=
    ∀ e f, e ≠ f → (lockLeft F e = lockLeft F f ∨ lockRight e = lockRight f) →
      Apart (value e) (value f)

def LockSchedule (F : Formula V C n) (value : LockEdge V n → ℕ → Prop) : Prop :=
    (∀ e, Meets (lockDeadline e) (value e)) ∧ LockApart F value

def LockBelowSix (F : Formula V C n) : Prop :=
    ∃ value : LockEdge V n → ℕ → Prop, ∃ p : LockEdge V n → ℕ,
      (∀ e, lockWeight e * p e < 6 ∧ Meets (p e) (value e)) ∧ LockApart F value

lemma read_locks {F : Formula V C n} (value : LockEdge V n → ℕ → Prop)
    (h : LockApart F value)
    (H : ∀ v i, Meets 2 (value (leftCopy (.short v i))) ∧
      Meets 2 (value (middle v i)) ∧ Meets 2 (value (rightCopy (.short v i))))
    (v : V) (i : Fin (n+1)) :
    (∀ t, value (leftCopy (.short v i)) t ↔ value (rightCopy (.short v i)) t) ∧
    (∀ t, value (leftCopy (.short v i)) (t+1) ↔ ¬ value (leftCopy (.short v i)) t) ∧
    (∀ t, value (rightCopy (.short v i)) (t+1) ↔ ¬ value (rightCopy (.short v i)) t) := by
  have lm := h (leftCopy (.short v i)) (middle v i) (by simp [leftCopy, middle]) (Or.inr rfl)
  have rm := h (rightCopy (.short v i)) (middle v i) (by simp [rightCopy, middle]) (Or.inl rfl)
  have hl := opposite_pairs (H v i).1 (H v i).2.1 lm
  have hr := opposite_pairs (H v i).2.2 (H v i).2.1 rm
  exact ⟨fun t => (hl.1 t).trans (hr.1 t).symm, hl.2.1, hr.2.1⟩

theorem locks_prevent_odd_gaps (F : Formula V C n) (h : LockBelowSix F) :
    ∃ value, IsSchedule F value := by
  obtain ⟨S,p,hp,ha⟩ := h
  have short (e : LockEdge V n) (he : lockWeight e = 2) : Meets 2 (S e) :=
    Meets.mono (by have hh := (hp e).1; rw [he] at hh; omega) (hp e).2
  have long (e : LockEdge V n) (he : lockWeight e = 1) : Meets 5 (S e) :=
    Meets.mono (by have hh := (hp e).1; rw [he] at hh; omega) (hp e).2
  have L := read_locks S ha (fun v i => ⟨short _ rfl, short _ rfl, short _ rfl⟩)
  let T (e : Edge V n) (t : ℕ) := S (leftCopy e) (t+1)
  have R (e : Edge V n) (t : ℕ) : T e t ↔ S (rightCopy e) (t+1) := by
    cases e <;> first | exact (L _ _).1 _ | rfl
  refine ⟨T, ?_, ?_⟩
  · intro e
    cases e with
    | short v i =>
      intro t
      obtain ⟨j,hj,hh⟩ := short (leftCopy (.short v i)) rfl (t+1)
      exact ⟨j,hj,by simpa only [T, Nat.add_right_comm] using hh⟩
    | signal v i =>
      exact locked_long_shift (L v i).2.2 (ha _ _ (by simp [rightCopy,leftCopy]) (Or.inr rfl)) (long _ rfl)
    | outbound v i =>
      exact locked_long_shift (L v i).2.2 (ha _ _ (by simp [rightCopy,leftCopy]) (Or.inr rfl)) (long _ rfl)
    | pad v i =>
      exact locked_long_shift (L v i).2.1 (ha _ _ (by simp [leftCopy]) (Or.inl rfl)) (long _ rfl)
    | start v =>
      exact locked_long_shift (L v 0).2.1 (ha _ _ (by simp [leftCopy]) (Or.inl rfl)) (long _ rfl)
  · intro e f ne h t z
    rcases h with h | h
    · exact ha _ _ (fun eq => ne (left_lift_inj eq))
        (Or.inl (by rw [left_lift,left_lift,h])) (t+1) z
    · exact ha _ _ (fun eq => ne (right_lift_inj eq))
        (Or.inr (by rw [right_lift,right_lift,h])) (t+1) ⟨(R _ _).mp z.1,(R _ _).mp z.2⟩

#print axioms locked_endpoints_inj
#print axioms locks_prevent_odd_gaps

end PolyPhase
