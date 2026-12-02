import Correct

namespace Coverage

structure Compatible (o : Ops A) (p : Ops B) (r : A → B → Prop) : Prop where
  zero : r o.z p.z
  one : r o.o p.o
  add : ∀ {a b x y}, r a x → r b y → r (o.add a b) (p.add x y)
  mul : ∀ {a b x y}, r a x → r b y → r (o.mul a b) (p.mul x y)

variable {o : Ops A} {p : Ops B} {r : A → B → Prop}

theorem list_lift (m : List T) (f : T → A) (g : T → B) (h : ∀ i∈m, r (f i) (g i)) :
    List.Forall₂ r (m.map f) (m.map g) := by
  induction m with
  | nil => exact .nil
  | cons x l ih =>
    exact .cons (h x (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem sums_rel (h : Compatible o p r) {a : List A} {b : List B}
    (hh : List.Forall₂ r a b) : r (sumA o a) (sumA p b) := by
  induction hh with
  | nil => exact h.zero
  | cons hh _ ih => exact h.add hh ih

def coeffRel (o : Ops A) (p : Ops B) (r : A → B → Prop) (D : ℕ)
    (a : Coefficients A D) (b : Coefficients B D) : Prop :=
  ∀ j≤D, r (atCoeff o a j) (atCoeff p b j)

theorem tab_rel (D : ℕ) (f : ℕ→A) (g : ℕ→B) (h : ∀ j≤D, r (f j) (g j)) :
    coeffRel o p r D (tab D f) (tab D g) := by
  intro j hj
  rw [at_tab _ _ hj,at_tab _ _ hj]
  exact h j hj

theorem wgt_rel (h : Compatible o p r) {θ : Fin k → A} {φ : Fin k → B}
    (hr : ∀ i, r (θ i) (φ i)) (j : Option (Fin k)) : r (wgt o θ j) (wgt p φ j) := by
  cases j with
  | none => exact h.one
  | some i => exact hr i

theorem form_rel (h : Compatible o p r) (D : ℕ) {θ : Fin k → A} {φ : Fin k → B}
    (hr : ∀ i, r (θ i) (φ i)) {a : List (Coefficients A D)} {b : List (Coefficients B D)}
    (hgs : List.Forall₂ (coeffRel o p r D) a b) (f : Form k) :
    coeffRel o p r D (cfForm o D θ a f) (cfForm p D φ b f) := by
  unfold cfForm
  apply tab_rel (o:=o) (p:=p) (r:=r) D _ _
  intro j hj
  apply sums_rel h
  apply list_lift
  intro ij _
  exact h.mul (wgt_rel h hr ij.2)
    (getD_rel hgs (tab_rel D _ _ fun _ _ => h.zero) ij.1 j hj)

theorem mul_rel (h : Compatible o p r) (D : ℕ) {a a' : Coefficients A D} {b b' : Coefficients B D}
    (h1 : coeffRel o p r D a b) (h2 : coeffRel o p r D a' b') :
    coeffRel o p r D (cfMul o D a a') (cfMul p D b b') := by
  unfold cfMul
  apply tab_rel (o:=o) (p:=p) (r:=r) D _ _
  intro j hj
  apply sums_rel h
  apply list_lift
  intro i hi
  exact h.mul (h1 _ (by have := List.mem_range.mp hi; omega)) (h2 _ (by omega))

theorem fold_rel (h : Compatible o p r) (D : ℕ) {θ : Fin k → A} {φ : Fin k → B}
    (hr : ∀ i, r (θ i) (φ i)) (prog : Program k) (a : List (Coefficients A D)) (b : List (Coefficients B D))
    (hgs : List.Forall₂ (coeffRel o p r D) a b) :
    List.Forall₂ (coeffRel o p r D) (prog.foldl (cfExtend o D θ) a)
      (prog.foldl (cfExtend p D φ) b) := by
  induction prog generalizing a b with
  | nil => exact hgs
  | cons ab l ih =>
    simp only [List.foldl_cons,cfExtend]
    exact ih _ _ (append_rel hgs (.cons (mul_rel h D
      (form_rel h D hr hgs ab.1) (form_rel h D hr hgs ab.2)) .nil))

theorem run_rel (h : Compatible o p r) (D : ℕ) {θ : Fin k → A} {φ : Fin k → B}
    (hr : ∀ i, r (θ i) (φ i)) (prog : Program k) (f : Form k) :
    coeffRel o p r D (cfRun o D θ prog f) (cfRun p D φ prog f) := by
  apply form_rel h D hr (fold_rel h D hr prog _ _ ?_)
  refine .cons (tab_rel D _ _ ?_) (.cons (tab_rel D _ _ ?_) .nil)
  · intro i _
    split
    · exact h.one
    · exact h.zero
  · intro i _
    split
    · exact h.one
    · exact h.zero

def dualOps (R : Type*) [Semiring R] : Ops (R × R) :=
  ⟨(0,0),(1,0),fun a b => (a.1+b.1,a.2+b.2),
    fun a b => (a.1*b.1,a.1*b.2+a.2*b.1)⟩

theorem castDual_rel {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    Compatible (dualOps R) (dualOps S) (fun a b => (f a.1,f a.2)=b) := by
  constructor
  · simp [dualOps]
  · simp [dualOps]
  · rintro a b _ _ rfl rfl
    simp [dualOps]
  · rintro a b _ _ rfl rfl
    simp [dualOps,map_add,map_mul]

end Coverage
