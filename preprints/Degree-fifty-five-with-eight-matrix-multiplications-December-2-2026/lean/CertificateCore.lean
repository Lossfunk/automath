import EvalRelation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Coverage

def oneAt {R : Type*} [Zero R] [One R] {k : ℕ} (l : Fin k) (i : Fin k) : R :=
  if i=l then 1 else 0

def column {R : Type*} [Semiring R] (P : Program k) (f : Form k) (D : ℕ) (x : Fin k → R)
    (l : Fin k) : Array R :=
  (cfRun (dualOps R) D (fun i => (x i,oneAt l i)) P f).map Prod.snd

def entry {R : Type*} [Zero R] (col : Array R) (j : ℕ) : R := col[j]?.getD 0

theorem entry_column {R : Type*} [Semiring R] (P : Program k) (f : Form k) (D : ℕ)
    (x : Fin k → R) (l : Fin k) (j : ℕ) :
    entry (column P f D x l) j = (atCoeff (dualOps R)
      (cfRun (dualOps R) D (fun i => (x i,oneAt l i)) P f) j).2 := by
  unfold entry column atCoeff
  rw [Array.getElem?_map]
  cases (cfRun (dualOps R) D (fun i => (x i,oneAt l i)) P f)[j]? <;> rfl

def minor {R : Type*} [Semiring R] (P : Program k) (f : Form k) (D : ℕ) (x : Fin k → R)
    (indices : Fin (D+1) → Fin k) : Matrix (Fin (D+1)) (Fin (D+1)) R :=
  fun i j => entry (column P f D x (indices j)) i.val

theorem map_oneAt {R S : Type*} [Semiring R] [Semiring S] (r : R→+*S)
    (i j : Fin k) : r (oneAt i j)=oneAt i j := by
  unfold oneAt
  split <;> simp

theorem cast_minor {R S : Type*} [CommSemiring R] [CommSemiring S] (r : R→+*S)
    (P : Program k) (f : Form k) (D : ℕ) (x : Fin k → R) (indices : Fin (D+1) → Fin k) :
    (minor P f D x indices).map r = minor P f D (fun i => r (x i)) indices := by
  ext i j
  unfold minor
  rw [Matrix.map_apply,entry_column,entry_column]
  have hr := run_rel (castDual_rel r) D
    (θ := fun i => (x i,oneAt (indices j) i))
    (φ := fun i => (r (x i),oneAt (indices j) i))
    (fun i => by simp [map_oneAt]) P f i.val (Nat.le_of_lt_succ i.isLt)
  exact congrArg Prod.snd hr

theorem nonzero_int_det (A : Matrix (Fin n) (Fin n) ℤ)
    {p : ℕ} (hp : 1 < p) (B : Matrix (Fin n) (Fin n) (ZMod p))
    (h : A.map (Int.castRingHom (ZMod p)) * B=1) : A.det ≠ 0 := by
  letI : Fact (1 < p) := ⟨hp⟩
  have hu := Matrix.isUnit_det_of_right_inverse h
  change IsUnit ((Int.castRingHom (ZMod p)).mapMatrix A).det at hu
  rw [← RingHom.map_det] at hu
  intro he
  rw [he,map_zero] at hu
  exact not_isUnit_zero hu

end Coverage
#print axioms Coverage.nonzero_int_det
