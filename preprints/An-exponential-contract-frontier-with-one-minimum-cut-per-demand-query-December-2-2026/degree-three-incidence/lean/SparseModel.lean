import SparsePath
open scoped BigOperators
namespace BipartiteContracts.Sparse
open Model (bit)

abbrev Original (n : ℕ) := Bool × Fin n
abbrev Place (n : ℕ) := Fin (n+1) ⊕ Fin n
abbrev Action (n : ℕ) := Original n × Place n
abbrev Wire (n : ℕ) := Original n × (Fin n × Bool)
abbrev Element (n : ℕ) := Original n ⊕ ((Fin n × Fin n) ⊕ Wire n)

def anchor (v : Original n) : Action n := (v,.inl 0)
def port (v : Original n) (j : Fin n) : Action n := (v,.inl j.castSucc)
def wirePin (w : Wire n) : Action n :=
  (w.1,.inl (if w.2.2 then w.2.1.succ else w.2.1.castSucc))
def wireSpace (w : Wire n) : Action n := (w.1,.inr w.2.1)

def endpoints (e : Element n) : Action n × Action n :=
  match e with
  | .inl v => (anchor v,anchor v)
  | .inr (.inl (i,j)) => (port (false,i) j,port (true,j) i)
  | .inr (.inr w) => (wirePin w,wireSpace w)

def side (a : Action n) : Bool :=
  match a.2 with
  | .inl _ => a.1.1
  | .inr _ => !a.1.1

theorem endpoints_bipartite (e : Element n) :
    (endpoints e).1 = (endpoints e).2 ∨ side (endpoints e).1 ≠ side (endpoints e).2 := by
  rcases e with v|⟨⟨i,j⟩|w⟩
  · exact Or.inl rfl
  · exact Or.inr (by simp [side,endpoints,port])
  · right
    rcases w with ⟨⟨b,i⟩,j,d⟩
    cases b <;> cases d <;> simp [side,endpoints,wirePin,wireSpace]

def elementWeight (m : Model n) (H : ℚ) (e : Element n) : ℚ :=
  match e with
  | .inl (false,i) => m.left i
  | .inl (true,i) => m.right i
  | .inr (.inl (i,j)) => m.edge i j
  | .inr (.inr _) => 4*H

noncomputable def localWires (a : Action n) : Finset (Wire n) :=
  Finset.univ.filter fun w => a=wirePin w ∨ a=wireSpace w

def oldCost (m : Model n) (v : Original n) : ℚ :=
  if v.1 then m.costR v.2 else m.costL v.2

noncomputable def actionCost (m : Model n) (H : ℚ) (a : Action n) : ℚ :=
  (if a=anchor a.1 then oldCost m a.1 else 0) + ∑ _w ∈ localWires a, H

abbrev State (n : ℕ) := Action n → Bool

def path (z : State n) (v : Original n) : Path n :=
  ⟨fun j => z (v,.inl j),fun j => z (v,.inr j)⟩

def read (z : State n) : Model.Choice n :=
  (fun i => z (anchor (false,i)), fun j => z (anchor (true,j)))

def lift (x : Model.Choice n) : State n :=
  fun (v,p) =>
    let b := if v.1 then x.2 v.2 else x.1 v.2
    match p with
    | .inl _ => b
    | .inr _ => !b

theorem read_lift (x : Model.Choice n) : read (lift x) = x := by
  cases x
  rfl

theorem path_lift (x : Model.Choice n) (v : Original n) :
    path (lift x) v = Path.straight n (if v.1 then x.2 v.2 else x.1 v.2) := rfl

theorem coherent_eq_lift (z : State n) (h : ∀ v, (path z v).good) :
    z = lift (read z) := by
  funext a
  rcases a with ⟨⟨s,i⟩,p⟩
  have he := Path.eq_straight _ (h (s,i))
  cases p with
  | inl j =>
    have hj := congrFun (congrArg Path.pin he) j
    cases s <;> exact hj
  | inr j =>
    have hj := congrFun (congrArg Path.spacer he) j
    cases s <;> exact hj

def covered (z : State n) (e : Element n) : Bool :=
  z (endpoints e).1 || z (endpoints e).2

noncomputable def coverage (m : Model n) (H : ℚ) (z : State n) : ℚ :=
  ∑ e, elementWeight m H e * bit (covered z e)

noncomputable def expense (m : Model n) (H : ℚ) (z : State n) : ℚ :=
  ∑ a, actionCost m H a * bit (z a)

noncomputable def utility (m : Model n) (H t : ℚ) (z : State n) : ℚ :=
  coverage m H z - t * expense m H z

noncomputable def baseReward (m : Model n) (z : State n) : ℚ :=
  (∑ i, m.left i * bit (z (anchor (false,i)))) +
  (∑ j, m.right j * bit (z (anchor (true,j)))) +
  ∑ i, ∑ j, m.edge i j * bit (z (port (false,i) j) || z (port (true,j) i))

theorem coverage_expand (m : Model n) (H : ℚ) (z : State n) :
    coverage m H z = baseReward m z + ∑ w : Wire n, 4*H*bit (z (wirePin w) || z (wireSpace w)) := by
  unfold coverage baseReward covered
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Sum.elim_inl,
    Sum.elim_inr,endpoints,elementWeight,Bool.or_self]
  ring

theorem oldCost_sum (m : Model n) (z : State n) :
    (∑ a : Action n, (if a=anchor a.1 then oldCost m a.1 else 0)*bit (z a))
      = Model.expense m (read z) := by
  rw [Fintype.sum_prod_type]
  have aux (v : Original n) :
      (∑ p : Place n, (if (v,p)=anchor v then oldCost m v else 0)*bit (z (v,p))) =
      oldCost m v * bit (z (anchor v)) := by
    rw [Finset.sum_eq_single (.inl 0)]
    · simp [anchor]
    · intro p _ hp
      simp [anchor,hp]
    · simp
  simp_rw [aux]
  simp [Fintype.sum_prod_type,Fintype.sum_bool,Model.expense,read,oldCost,add_comm]

theorem wireCost_sum (H : ℚ) (z : State n) :
    (∑ a : Action n, (∑ _w ∈ localWires a, H)*bit (z a))
    = ∑ w : Wire n, H*(bit (z (wirePin w)) + bit (z (wireSpace w))) := by
  classical
  simp only [Finset.sum_mul,localWires,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  have hd : wirePin w ≠ wireSpace w := by simp [wirePin,wireSpace]
  have aux (a : Action n) :
      (if a = wirePin w ∨ a = wireSpace w then H * bit (z a) else 0) =
      (if a = wirePin w then H * bit (z a) else 0) +
      (if a = wireSpace w then H * bit (z a) else 0) := by
    by_cases ha : a = wirePin w
    · subst a
      simp [hd]
    · simp [ha]
  simp [aux,Finset.sum_add_distrib,mul_add]

theorem expense_expand (m : Model n) (H : ℚ) (z : State n) :
    expense m H z = Model.expense m (read z) +
      ∑ w : Wire n, H*(bit (z (wirePin w)) + bit (z (wireSpace w))) := by
  simp only [expense,actionCost,add_mul,Finset.sum_add_distrib,oldCost_sum,wireCost_sum]

theorem utility_expand (m : Model n) (H t : ℚ) (z : State n) :
    utility m H t z = baseReward m z - t*Model.expense m (read z) +
      ∑ v : Original n, (path z v).weight H t := by
  rw [utility,coverage_expand,expense_expand,mul_add]
  have he :
      (∑ w : Wire n, 4*H*bit (z (wirePin w) || z (wireSpace w))) -
      t * ∑ w : Wire n, H*(bit (z (wirePin w)) + bit (z (wireSpace w))) =
      ∑ v : Original n, (path z v).weight H t := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Path.weight,path,wire,wirePin,wireSpace,if_true,if_false,Bool.false_eq_true]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [he]

end BipartiteContracts.Sparse
