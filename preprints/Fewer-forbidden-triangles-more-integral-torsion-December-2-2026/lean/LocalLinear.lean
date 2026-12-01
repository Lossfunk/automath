import LocalData
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Tactic.Abel

noncomputable section
namespace TriangleLocal
abbrev Vec := Nat →₀ ℤ

noncomputable def lin : Chain → Vec
  | [] => 0
  | (r,k)::v => Finsupp.single r k + lin v

def scale (k : ℤ) (t : Chain) : Chain := t.map (fun (r,a) => (r,k*a))

def applyRaw (f : Nat → Chain) (s : Chain) : Chain :=
  s.flatMap (fun (r,a) => scale a (f r))

noncomputable def linColumn (f : Nat → Chain) (r : Nat) : ℤ →+ Vec :=
  { toFun := fun k => k • lin (f r)
    map_zero' := zero_smul _ _
    map_add' := fun a b => add_zsmul _ a b }

noncomputable def linMap (f : Nat → Chain) : Vec →+ Vec := Finsupp.liftAddHom (linColumn f)

theorem lmap_single (f : Nat → Chain) (r : Nat) (k : ℤ) :
    linMap f (Finsupp.single r k) = k • lin (f r) := by
  unfold linMap
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem lin_append (v w : Chain) : lin (v ++ w) = lin v + lin w := by
  induction v with
  | nil => simp [lin]
  | cons a v ih =>
      obtain ⟨r,k⟩ := a
      simp [lin,ih,add_assoc]

theorem lin_scale (k : ℤ) (v : Chain) : lin (scale k v) = k • lin v := by
  induction v with
  | nil => simp [scale,lin]
  | cons a v ih =>
      obtain ⟨r,q⟩ := a
      change Finsupp.single r (k*q) + lin (scale k v) = k • (Finsupp.single r q + lin v)
      rw [ih,zsmul_add,Finsupp.smul_single,zsmul_eq_mul]
      rfl

theorem lin_raw (f : Nat → Chain) (v : Chain) : lin (applyRaw f v) = linMap f (lin v) := by
  induction v with
  | nil => simp [applyRaw,lin]
  | cons a v ih =>
      obtain ⟨r,k⟩ := a
      change lin (scale k (f r) ++ applyRaw f v) = linMap f (Finsupp.single r k + lin v)
      rw [lin_append,lin_scale,ih,map_add,lmap_single]

def addTerm (rk : Nat × ℤ) : Chain → Chain
  | [] => if rk.2 = 0 then [] else [rk]
  | q::v =>
    if rk.1 = q.1 then
      let k := rk.2 + q.2
      if k = 0 then v else (q.1,k)::v
    else q :: addTerm rk v

theorem lin_insert (rk : Nat × ℤ) (v : Chain) :
    lin (addTerm rk v) = Finsupp.single rk.1 rk.2 + lin v := by
  obtain ⟨r,k⟩ := rk
  induction v with
  | nil => by_cases hk : k = 0 <;> simp [addTerm,lin,hk]
  | cons a v ih =>
      obtain ⟨s,q⟩ := a
      by_cases h : r = s
      · subst s
        by_cases hz : k + q = 0
        · simp only [addTerm,if_pos rfl,hz,if_true,lin]
          rw [← add_assoc,← Finsupp.single_add,hz]
          simp
        · simp [addTerm,hz,lin,Finsupp.single_add,add_assoc]
      · simp [addTerm,lin,h,ih]
        abel

def norm : Chain → Chain
  | [] => []
  | rk::v => addTerm rk (norm v)

theorem lin_norm (v : Chain) : lin (norm v) = lin v := by
  induction v with
  | nil => rfl
  | cons x v ih =>
      obtain ⟨r,k⟩ := x
      simp [norm,lin_insert,lin,ih]

def agrees (u v : Chain) : Prop := norm (u ++ scale (-1) v) = []
instance (u v : Chain) : Decidable (agrees u v) := by unfold agrees; infer_instance

theorem agrees_vec {u v : Chain} (e : agrees u v) : lin u = lin v := by
  have h := congrArg lin e
  rw [lin_norm,lin_append,lin_scale,neg_one_zsmul] at h
  exact sub_eq_zero.mp (by simpa only [lin,sub_eq_add_neg] using h)

def arBits (s : Nat) : List Nat := (List.range 12).filter (fun i => s.testBit i)
def src (i : Nat) := i / 3
def dst (i : Nat) := if i%3 < src i then i%3 else i%3+1

def distinctEnds : List Nat → Bool
  | [] => true
  | a::as => as.all (fun b => decide (src a ≠ src b ∧ dst a ≠ dst b)) && distinctEnds as

def containsTriangle (s : Nat) : Bool :=
  let es := arBits s
  es.any fun a => es.any fun b => es.any fun c =>
    (dst a == src b) && (dst b == src c) && (dst c == src a)

def actualCells (k : Nat) : List Nat :=
  (List.range 4096).filter fun s =>
    (arBits s).length == k && distinctEnds (arBits s) && !containsTriangle s

def actualTriangles : List Nat :=
  (List.range 4096).filter fun s =>
    (arBits s).length == 3 && distinctEnds (arBits s) && containsTriangle s

def bd (s : Nat) : Chain :=
  ((arBits s).zipIdx).map fun (i,j) => (s ^^^ (1 <<< i), if j%2=0 then 1 else -1)

end TriangleLocal
