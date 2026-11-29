import Reduction

namespace PolyPhase

inductive Edge (V : Type) (n : ℕ)
| short : V → Fin (n+1) → Edge V n
| signal : V → Fin (n+1) → Edge V n
| outbound : V → Fin (n+1) → Edge V n
| pad : V → Fin (n+1) → Edge V n
| start : V → Edge V n

inductive Left (V C : Type) (n : ℕ)
| stage : V → Fin (n+1) → Left V C n
| clause : C → Left V C n
| dummySignal : V → Fin (n+1) → Left V C n
| endOfChain : V → Left V C n

inductive Right (V : Type) (n : ℕ)
| stage : V → Fin (n+1) → Right V n
| dummyPad : V → Fin (n+1) → Right V n
| dummyStart : V → Right V n

variable {V C : Type} {n : ℕ}

def Edge.deadline : Edge V n → ℕ
| .short .. => 2
| _ => 4

def Edge.right : Edge V n → Right V n
| .short v i | .signal v i | .outbound v i => .stage v i
| .pad v i => .dummyPad v i
| .start v => .dummyStart v

noncomputable def Edge.left (F : Formula V C n) : Edge V n → Left V C n
| .short v i | .pad v i => .stage v i
| .signal v i => by
  classical
  exact if h : ∃ q, F.port q = (v,i) then .clause h.choose.1 else .dummySignal v i
| .outbound v i =>
  if h : i.val+1 < n+1 then .stage v ⟨i.val+1,h⟩ else .endOfChain v
| .start v => .stage v 0

def Edge.inbound (v : V) (i : Fin (n+1)) : Edge V n :=
  if h : i.val = 0 then .start v else .outbound v ⟨i.val-1, by omega⟩

lemma left_signal (F : Formula V C n) (v : V) (i : Fin (n+1)) (c : C) :
    Edge.left F (.signal v i) = .clause c ↔ ∃ j, F.port (c,j) = (v,i) := by
  classical
  simp only [Edge.left]
  split
  · rename_i h
    constructor
    · intro e
      have eq : h.choose.1 = c := Left.clause.inj e
      exact ⟨h.choose.2, by simpa only [← eq, Prod.eta] using h.choose_spec⟩
    · rintro ⟨j, z⟩
      have e := F.injective (h.choose_spec.trans z.symm)
      exact congrArg (fun q : C × Fin 4 => Left.clause (V:=V) (n:=n) q.1) e
  · rename_i h
    constructor
    · intro e; cases e
    · rintro ⟨j, z⟩
      exact False.elim (h ⟨(c,j), z⟩)

lemma left_stage (F : Formula V C n) (e : Edge V n) (v : V) (i : Fin (n+1)) :
    Edge.left F e = .stage v i ↔
      e = .short v i ∨ e = .inbound v i ∨ e = .pad v i := by
  cases e with
  | short w j => simp [Edge.left, Edge.inbound]; split <;> simp
  | pad w j => simp [Edge.left, Edge.inbound]; split <;> simp
  | signal w j =>
    classical
    simp only [Edge.left, Edge.inbound]
    split <;> split <;> simp
  | start w =>
    simp only [Edge.left, Edge.inbound]
    split
    · rename_i h
      have eq : i = 0 := Fin.ext h
      simp [eq]
    · rename_i h
      have ne : (0 : Fin (n+1)) ≠ i := fun eq => h (by simpa using congrArg Fin.val eq.symm)
      simp [ne]
  | outbound w j =>
    simp only [Edge.left, Edge.inbound]
    split
    · rename_i js
      split
      · rename_i iz
        have ne : (⟨j.val+1, js⟩ : Fin (n+1)) ≠ i := by
          intro z
          have z' := congrArg Fin.val z
          change j.val+1 = i.val at z'
          omega
        simp [ne]
      · rename_i iz
        simp only [Left.stage.injEq, Edge.outbound.injEq, reduceCtorEq, false_or, or_false]
        simp only [Fin.ext_iff, Fin.val_mk]
        constructor <;> rintro ⟨e, h⟩ <;> exact ⟨e, by omega⟩
    · rename_i js
      split
      · simp
      · simp only [reduceCtorEq, Edge.outbound.injEq, false_or, or_false]
        refine ⟨False.elim, ?_⟩
        rintro ⟨_, z⟩
        have ji := i.isLt
        have z' := congrArg Fin.val z
        change j.val = i.val-1 at z'
        omega

lemma right_stage (e : Edge V n) (v : V) (i : Fin (n+1)) :
    Edge.right e = .stage v i ↔ e = .short v i ∨ e = .signal v i ∨ e = .outbound v i := by
  cases e <;> simp [Edge.right]

lemma right_pendant {e f : Edge V n} (h : Edge.right e = Edge.right f)
    (hn : ∀ v i, Edge.right e ≠ .stage v i) : e = f := by
  cases e <;> cases f <;> simp_all [Edge.right]

lemma left_pendant {F : Formula V C n} {e f : Edge V n}
    (h : Edge.left F e = Edge.left F f)
    (hs : ∀ v i, Edge.left F e ≠ .stage v i) (hc : ∀ c, Edge.left F e ≠ .clause c) :
    e = f := by
  classical
  cases e <;> cases f <;> simp only [Edge.left] at h hs hc <;>
    repeat' first | split at h | split at hs | split at hc
  all_goals simp_all
  apply Fin.ext
  have last (a b : Fin (n+1)) (ha : n ≤ a.val) (hb : n ≤ b.val) : a.val = b.val := by
    have := a.isLt
    have := b.isLt
    omega
  exact last _ _ (by assumption) (by assumption)

lemma endpoints_injective (F : Formula V C n) :
    Function.Injective (fun e : Edge V n => (Edge.left F e, Edge.right e)) := by
  classical
  intro e f hp
  have l := congrArg Prod.fst hp
  have r := congrArg Prod.snd hp
  change Edge.left F e = Edge.left F f at l
  change Edge.right e = Edge.right f at r
  by_cases hr : ∃ v i, Edge.right e = .stage v i
  · obtain ⟨v,i,k⟩ := hr
    rcases (right_stage e v i).mp k with rfl | rfl | rfl <;>
      rcases (right_stage f v i).mp (r.symm.trans k) with rfl | rfl | rfl
    all_goals try rfl
    all_goals simp only [Edge.left] at l
    all_goals try split at l
    all_goals try split at l
    all_goals try contradiction
    all_goals
      have q := (Left.stage.inj l).2
      have z := congrArg Fin.val q
      simp only [Fin.val_mk] at z
      omega
  · exact right_pendant r (fun v i z => hr ⟨v,i,z⟩)

def Calendar.value (S : Calendar V n) : Edge V n → ℕ → Prop
| .short v i => S.short v i
| .signal v i => S.signal v i
| .outbound v i => S.outbound v i
| .pad v i => S.pad v i
| .start v => S.start v

def Calendar.fromValue (value : Edge V n → ℕ → Prop) : Calendar V n :=
  ⟨fun v i => value (.short v i), fun v i => value (.signal v i),
   fun v i => value (.outbound v i), fun v i => value (.pad v i), fun v => value (.start v)⟩

@[simp] lemma from_value (value : Edge V n → ℕ → Prop) (e : Edge V n) :
    (Calendar.fromValue value).value e = value e := by cases e <;> rfl

@[simp] lemma value_inbound (S : Calendar V n) (v : V) (i : Fin (n+1)) :
    S.value (.inbound v i) = S.inbound v i := by simp only [Edge.inbound, Calendar.inbound]; split <;> rfl

def IsSchedule (F : Formula V C n) (value : Edge V n → ℕ → Prop) : Prop :=
  (∀ e, Meets e.deadline (value e)) ∧
  (∀ e f, e ≠ f → (Edge.left F e = Edge.left F f ∨ Edge.right e = Edge.right f) → Apart (value e) (value f))

lemma three_safe {T : Type} (p : T → ℕ → Prop) {a b c e f : T}
    (ab : Apart (p a) (p b)) (ac : Apart (p a) (p c)) (bc : Apart (p b) (p c))
    (he : e = a ∨ e = b ∨ e = c) (hf : f = a ∨ f = b ∨ f = c) (hn : e ≠ f) :
    Apart (p e) (p f) := by
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
  all_goals first | contradiction | assumption | apply Apart.symm; assumption

lemma schedule_of_valid {F : Formula V C n} {S : Calendar V n} (h : S.Valid F) :
    IsSchedule F S.value := by
  refine ⟨?_, ?_⟩
  · intro e
    cases e <;> first | exact h.short_met _ _ | exact h.signal_met _ _ |
      exact h.outbound_met _ _ | exact h.pad_met _ _ | exact h.start_met _
  · intro e f hn adj
    rcases adj with l | r
    · by_cases hs : ∃ v i, Edge.left F e = .stage v i
      · obtain ⟨v,i,k⟩ := hs
        exact three_safe S.value (a := .short v i) (b := .inbound v i) (c := .pad v i) (by simpa only [value_inbound] using h.left_in v i) (h.left_pad v i)
          (by simpa only [value_inbound] using h.left_long v i) ((left_stage F e v i).mp k)
          ((left_stage F f v i).mp (l.symm.trans k)) hn
      · by_cases hc : ∃ c, Edge.left F e = .clause c
        · obtain ⟨c,k⟩ := hc
          have k' := l.symm.trans k
          cases e <;> cases f <;> try solve | simp [Edge.left] at k | simp [Edge.left] at k'
          all_goals try solve | (simp only [Edge.left] at k; split at k <;> contradiction) |
            (simp only [Edge.left] at k'; split at k' <;> contradiction)
          rename_i v i w j
          obtain ⟨x,hx⟩ := (left_signal F v i c).mp k
          obtain ⟨y,hy⟩ := (left_signal F w j c).mp k'
          have nxy : x ≠ y := by
            intro eq
            have p := hx.symm.trans (eq ▸ hy)
            exact hn (by simpa [Edge.signal.injEq] using p)
          simpa only [hx, hy, Calendar.value] using h.clause c x y nxy
        · exact False.elim (hn (left_pendant l (fun v i z => hs ⟨v,i,z⟩) (fun c z => hc ⟨c,z⟩)))
    · by_cases hr : ∃ v i, Edge.right e = .stage v i
      · obtain ⟨v,i,k⟩ := hr
        exact three_safe S.value (a := .short v i) (b := .signal v i) (c := .outbound v i) (h.right_signal v i) (h.right_out v i) (h.right_long v i)
          ((right_stage e v i).mp k) ((right_stage f v i).mp (r.symm.trans k)) hn
      · exact False.elim (hn (right_pendant r (fun v i z => hr ⟨v,i,z⟩)))


lemma inbound_ne_short (v : V) (i : Fin (n+1)) : Edge.inbound v i ≠ .short v i := by
  simp only [Edge.inbound]
  split <;> simp

lemma inbound_ne_pad (v : V) (i : Fin (n+1)) : Edge.inbound v i ≠ .pad v i := by
  simp only [Edge.inbound]
  split <;> simp

lemma valid_of_schedule {F : Formula V C n} {value : Edge V n → ℕ → Prop} (h : IsSchedule F value) :
    (Calendar.fromValue value).Valid F := by
  let S := Calendar.fromValue value
  have l (v : V) (i : Fin (n+1)) : Edge.left F (.inbound v i) = .stage v i :=
    (left_stage F _ v i).mpr (Or.inr (Or.inl rfl))
  refine ⟨fun v i => h.1 (.short v i), fun v i => h.1 (.signal v i),
    fun v i => h.1 (.outbound v i), fun v i => h.1 (.pad v i), fun v => h.1 (.start v),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v i
    exact h.2 (.short v i) (.signal v i) (by simp) (Or.inr rfl)
  · intro v i
    exact h.2 (.short v i) (.outbound v i) (by simp) (Or.inr rfl)
  · intro v i
    exact h.2 (.signal v i) (.outbound v i) (by simp) (Or.inr rfl)
  · intro v i
    simpa using (show Apart (S.value (.short v i)) (S.value (.inbound v i)) from by
      simp only [S, from_value]
      exact h.2 _ _ (inbound_ne_short v i).symm (Or.inl (l v i).symm))
  · intro v i
    exact h.2 (.short v i) (.pad v i) (by simp) (Or.inl rfl)
  · intro v i
    simpa using (show Apart (S.value (.inbound v i)) (S.value (.pad v i)) from by
      simp only [S, from_value]
      exact h.2 _ _ (inbound_ne_pad v i) (Or.inl (l v i)))
  · intro c j k ne
    have a := (left_signal F (F.port (c,j)).1 (F.port (c,j)).2 c).mpr ⟨j, rfl⟩
    have b := (left_signal F (F.port (c,k)).1 (F.port (c,k)).2 c).mpr ⟨k, rfl⟩
    apply h.2 _ _ _ (Or.inl (a.trans b.symm))
    intro eq
    have z := F.injective (Prod.ext (Edge.signal.inj eq).1 (Edge.signal.inj eq).2)
    exact ne (congrArg Prod.snd z)

theorem schedule_iff_satisfiable (F : Formula V C n) :
    (∃ value, IsSchedule F value) ↔ ∃ b, F.Satisfied b :=
  ⟨fun ⟨_,h⟩ => extract_assignment (valid_of_schedule h),
   fun ⟨_,h⟩ => let ⟨S,g,_⟩ := construct_calendar h; ⟨S.value, schedule_of_valid g⟩⟩

theorem four_day_schedule_of_satisfiable (F : Formula V C n) (h : ∃ b, F.Satisfied b) :
    ∃ value, IsSchedule F value ∧ ∀ e t, value e (t+4) ↔ value e t := by
  obtain ⟨_,h⟩ := h
  obtain ⟨S, hv, hs, hsi, ho, hp, hb⟩ := construct_calendar h
  refine ⟨S.value, schedule_of_valid hv, ?_⟩
  intro e
  cases e <;> first | exact hs _ _ | exact hsi _ _ | exact ho _ _ | exact hp _ _ | exact hb _

def Formula.fromClauses {m : ℕ} (f : Fin m → Fin 4 → V) : Formula V (Fin m) (4*m) where
  port q := (f q.1 q.2, ⟨4*q.1.val+q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩)
  injective := by
    intro a b e
    have h := congrArg (fun p : V × Fin (4*m+1) => p.2.val) e
    change 4*a.1.val + a.2.val = 4*b.1.val + b.2.val at h
    have ha := a.2.isLt
    have hb := b.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem raw_reduction {m : ℕ} (f : Fin m → Fin 4 → V) :
    (∃ value, IsSchedule (Formula.fromClauses f) value) ↔
      ∃ b : V → Bool, ∀ c, Balanced (fun j => b (f c j)) :=
  schedule_iff_satisfiable _

lemma Meets.mono {p q : ℕ} {X : ℕ → Prop} (hle : p ≤ q) (h : Meets p X) :
    Meets q X := fun t => by
  obtain ⟨j,hj,hx⟩ := h t
  exact ⟨j, lt_of_lt_of_le hj hle, hx⟩

/-- The strict threshold is 5/4; a just-subthreshold integer gap is not larger
than the original deadline for either of the two deadline values. -/
theorem below_five_quarters_is_feasible (F : Formula V C n) (value : Edge V n → ℕ → Prop)
    (gaps : Edge V n → ℕ)
    (h : ∀ e, 4 * gaps e < 5 * e.deadline)
    (hm : ∀ e, Meets (gaps e) (value e))
    (hc : ∀ e f, e ≠ f →
      (Edge.left F e = Edge.left F f ∨ Edge.right e = Edge.right f) → Apart (value e) (value f)) :
    IsSchedule F value := by
  refine ⟨fun e => Meets.mono ?_ (hm e), hc⟩
  have he := h e
  cases e <;> simp only [Edge.deadline] at he ⊢ <;> omega

#print axioms endpoints_injective
#print axioms raw_reduction
#print axioms four_day_schedule_of_satisfiable
#print axioms below_five_quarters_is_feasible

end PolyPhase
