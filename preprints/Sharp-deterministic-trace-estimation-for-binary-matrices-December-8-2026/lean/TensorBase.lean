import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace BinaryTrace

@[reducible] def Vec (K : Type) : ℕ → Type
  | 0 => K
  | q+1 => Vec K q × Vec K q

@[reducible] def Mat (K : Type) : ℕ → Type
  | 0 => K
  | q+1 => (Mat K q × Mat K q) × (Mat K q × Mat K q)

def addV {K : Type} [Add K] : {q : ℕ} → Vec K q → Vec K q → Vec K q
  | 0,x,y => x+y
  | q+1,x,y => (addV x.1 y.1,addV x.2 y.2)

def zeroV (K : Type) [Zero K] : (q : ℕ) → Vec K q
  | 0 => 0
  | q+1 => (zeroV K q,zeroV K q)

def scale {K : Type} [Mul K] : {q : ℕ} → K → Vec K q → Vec K q
  | 0,t,x => t*x
  | q+1,t,x => (scale t x.1,scale t x.2)

def dot {K : Type} [Add K] [Mul K] : {q : ℕ} → Vec K q → Vec K q → K
  | 0,x,y => x*y
  | q+1,x,y => dot x.1 y.1+dot x.2 y.2

def mv {K : Type} [Add K] [Mul K] : {q : ℕ} → Mat K q → Vec K q → Vec K q
  | 0,A,x => A*x
  | q+1,A,x => (addV (mv A.1.1 x.1) (mv A.1.2 x.2),
    addV (mv A.2.1 x.1) (mv A.2.2 x.2))

def trace {K : Type} [Add K] : {q : ℕ} → Mat K q → K
  | 0,A => A
  | q+1,A => trace A.1.1+trace A.2.2

/-- Symmetric cross blocks only where two row/column prefixes first split.
No recursive condition is imposed inside the off-diagonal blocks. -/
def standing {K : Type} : {q : ℕ} → Mat K q → Prop
  | 0,_ => True
  | q+1,A => standing A.1.1 ∧ standing A.2.2 ∧ A.1.2=A.2.1

def quad {K : Type} [Add K] [Mul K] {q : ℕ} (A : Mat K q) (x : Vec K q) : K := dot x (mv A x)

mutual
def reProbe (K : Type) [Neg K] [Mul K] [One K] [Zero K] : (q : ℕ) → Vec K q
  | 0 => (1:K)
  | q+1 => (reProbe K q, scale (-1:K) (imProbe K q))
def imProbe (K : Type) [Neg K] [Mul K] [One K] [Zero K] : (q : ℕ) → Vec K q
  | 0 => (0:K)
  | q+1 => (imProbe K q, reProbe K q)
end

lemma dot_addV {K : Type} [CommRing K] : ∀ {q} (x y z : Vec K q),
    dot x (addV y z)=dot x y+dot x z := by
  intro q
  induction q with
  | zero => intro x y z; exact mul_add x y z
  | succ q ih =>
    intro x y z
    simp only [dot,addV,ih]
    ring

lemma dot_scale_left {K : Type} [CommRing K] : ∀ {q} (x y : Vec K q) (a : K),
    dot (scale a x) y=a*dot x y := by
  intro q
  induction q with
  | zero => intro x y a; exact mul_assoc a x y
  | succ q ih =>
    intro x y a
    simp only [dot,scale,ih]
    ring

lemma dot_scale_right {K : Type} [CommRing K] : ∀ {q} (x y : Vec K q) (a : K),
    dot x (scale a y)=a*dot x y := by
  intro q
  induction q with
  | zero => intro x y a; change x*(a*y)=a*(x*y); ring
  | succ q ih =>
    intro x y a
    simp only [dot,scale,ih]
    ring

lemma scale_addV {K : Type} [CommRing K] : ∀ {q} (x y : Vec K q) (a : K),
    scale a (addV x y)=addV (scale a x) (scale a y) := by
  intro q
  induction q with
  | zero => intro x y a; exact mul_add a x y
  | succ q ih =>
    intro x y a
    simp [scale,addV,ih]

lemma mv_scale {K : Type} [CommRing K] : ∀ {q} (A : Mat K q) (x : Vec K q) (a : K),
    mv A (scale a x)=scale a (mv A x) := by
  intro q
  induction q with
  | zero => intro A x a; change A*(a*x)=a*(A*x); ring
  | succ q ih =>
    intro A x a
    simp [scale,mv,ih,scale_addV]

/-- The paired real/imaginary parity energies recover the trace exactly. -/
theorem parity_trace {K : Type} [CommRing K] {q : ℕ} (A : Mat K q)
    (hA : standing A) :
    quad A (reProbe K q)+quad A (imProbe K q)=trace A := by
  induction q with
  | zero => simp [quad,dot,mv,reProbe,imProbe,trace]
  | succ q ih =>
    obtain ⟨hA,hD,hBC⟩ := hA
    have u := ih A.1.1 hA
    have v := ih A.2.2 hD
    unfold quad at *
    simp only [reProbe,imProbe,mv,dot,dot_addV,mv_scale,dot_scale_left,dot_scale_right,trace]
    rw [hBC]
    linear_combination u+v

#print axioms parity_trace
end BinaryTrace
