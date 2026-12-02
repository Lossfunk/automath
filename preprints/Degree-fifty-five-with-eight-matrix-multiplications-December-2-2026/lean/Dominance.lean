import Differentiation
import CertificateCore
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

open scoped BigOperators Matrix
open Filter Topology
namespace Coverage

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

theorem det_cast_nonzero [CharZero K] (P : Program k) (f : Form k) (D : ℕ) (x : Fin k → ℤ)
    (indices : Fin (D+1) → Fin k) (h : (minor P f D x indices).det ≠ 0) :
    IsUnit (minor P f D (fun i => (x i : K)) indices).det := by
  have hh := (Int.cast_ne_zero.mpr h : ((minor P f D x indices).det : K) ≠ 0)
  rw [Int.cast_det] at hh
  have hmap := cast_minor (Int.castRingHom K) P f D x indices
  change ((minor P f D x indices).map (Int.castRingHom K)).det ≠ 0 at hh
  rw [hmap] at hh
  exact isUnit_iff_ne_zero.mpr hh

theorem derivative_surj (P : Program k) (f : Form k) (D : ℕ) (x : Param K k)
    (indices : Fin (D+1) → Fin k) (h : IsUnit (minor P f D x indices).det) :
    Function.Surjective (derivative P f D x) := by
  classical
  intro z
  let A := minor P f D x indices
  let y := A⁻¹ *ᵥ z
  let v : Param K k := ∑ j : Fin (D+1), y j • (oneAt (indices j) : Param K k)
  refine ⟨v,?_⟩
  funext i
  have he : derivative P f D x v i = (A *ᵥ y) i := by
    unfold v
    rw [map_sum,Finset.sum_apply,Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    change y j * (derivative P f D x (oneAt (indices j))) i = A i j*y j
    rw [derivative_direction]
    unfold A minor
    rw [entry_column,mul_comm]
  rw [he]
  have hz : A *ᵥ y = z := by
    unfold y
    rw [Matrix.mulVec_mulVec,A.mul_nonsing_inv h,Matrix.one_mulVec]
  rw [hz]

theorem neighbourhood_out (P : Program k) (f : Form k) (D : ℕ) (x : Param K k)
    (indices : Fin (D+1) → Fin k) (h : IsUnit (minor P f D x indices).det) :
    Set.range (outVec P f D) ∈ 𝓝 (outVec P f D x) := by
  have he := (strict_derivative P f D x).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (derivative_surj P f D x indices h))
  rw [← he]
  exact Filter.mem_map.mpr (Filter.Eventually.of_forall (fun y => ⟨y,rfl⟩))

theorem vector_coeff (P : Program k) (f : Form k) (D : ℕ) (x : Param K k) (i : Fin (D+1)) :
    outVec P f D x i = (polynomial x P f).coeff i.val := run_poly P f D x i.val (Nat.le_of_lt_succ i.isLt)

def vanishingHull {I : Type*} (S : Set (I→K)) : Set (I→K) :=
  {z | ∀ Q : MvPolynomial I K, (∀ w∈S, MvPolynomial.eval w Q=0) → MvPolynomial.eval z Q=0}

def circuits (m N : ℕ) : Set (Fin (N+1) → K) :=
  {z | ∃ p : Polynomial K, outputIn p m ∧ ∀ i, z i=p.coeff i.val}

def degreePlane (D N : ℕ) : Set (Fin (N+1) → K) :=
  {z | ∀ i, D < i.val → z i=0}

theorem vanish_on_nhds {I : Type*} [Fintype I] (Q : MvPolynomial I K) (a b : I→K)
    (h : ∀ᶠ x in 𝓝 a, MvPolynomial.eval x Q=0) : MvPolynomial.eval b Q=0 := by
  let affine (t : K) : I→K := fun i => a i + t*(b i-a i)
  let q : Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i)+Polynomial.X*Polynomial.C (b i-a i)) Q
  have hc : ContinuousAt affine 0 := by unfold affine; fun_prop
  have hz : affine 0 = a := by funext i; simp [affine]
  have he (t : K) : q.eval t = MvPolynomial.eval (affine t) Q := by
    unfold q affine
    change (Polynomial.evalRingHom t) (MvPolynomial.eval₂Hom Polynomial.C _ Q) = _
    have hh : (Polynomial.evalRingHom t).comp
        (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i)+Polynomial.X*Polynomial.C (b i-a i))) =
        MvPolynomial.eval (fun i => a i + t*(b i-a i)) := by
      apply MvPolynomial.ringHom_ext <;> simp
    exact DFunLike.congr_fun hh Q
  have ht : ∀ᶠ t in 𝓝 (0:K), q.IsRoot t := by
    have hl : Tendsto affine (𝓝 0) (𝓝 a) := by rw [← hz]; exact hc
    filter_upwards [hl.eventually h] with t ht
    exact (he t).trans ht
  have hq : q=0 := q.eq_zero_of_infinite_isRoot (infinite_of_mem_nhds 0 ht)
  have h1 := he 1
  have ht1 : affine 1=b := by funext i; simp [affine]
  simpa [hq,ht1] using h1.symm

/-- A single exact nonsingular Jacobian minor in a structurally bounded-degree
family certifies the entire coefficient plane in the full ambient closure. -/
theorem degree_in_hull_of_nhds (P : Program k) (f : Form k) (D N : ℕ) (hD : D≤N)
    (hdeg : bound P f ≤ D) (a : Fin (D+1) → K)
    (h : Set.range (outVec P f D) ∈ 𝓝 a) :
    (degreePlane D N : Set (Fin (N+1) → K)) ⊆ vanishingHull (circuits P.length N) := by
  intro y hy Q hQ
  let zExt (v : Fin (D+1) → K) : Fin (N+1) → K :=
    fun i => if hi : i.val≤D then v ⟨i.val,by omega⟩ else 0
  let zLow (y : Fin (N+1) → K) : Fin (D+1) → K :=
    fun j => y ⟨j.val,by have := j.isLt; omega⟩
  let q : MvPolynomial (Fin (D+1)) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if hi : i.val≤D then MvPolynomial.X ⟨i.val,by omega⟩ else 0) Q
  have he (v : Fin (D+1) → K) : MvPolynomial.eval v q = MvPolynomial.eval (zExt v) Q := by
    unfold q
    have hh : (MvPolynomial.eval v).comp (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (N+1) => if hi : i.val≤D then MvPolynomial.X ⟨i.val,by omega⟩ else 0)) =
        MvPolynomial.eval (zExt v) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i
        by_cases hi : i.val≤D <;> simp [zExt,hi]
    exact DFunLike.congr_fun hh Q
  have hr : ∀ᶠ v in 𝓝 a, MvPolynomial.eval v q=0 := by
    filter_upwards [h] with v hv
    obtain ⟨θ,rfl⟩ := hv
    rw [he]
    apply hQ
    refine ⟨polynomial θ P f, pol_output θ P f, ?_⟩
    intro i
    by_cases hi : i.val≤D
    · simp [zExt,hi,vector_coeff]
    · have hd : (polynomial θ P f).natDegree < i.val :=
        lt_of_le_of_lt ((degree_bound P f θ).trans hdeg) (by omega)
      simp [zExt,hi,Polynomial.coeff_eq_zero_of_natDegree_lt hd]
  have result := vanish_on_nhds q a (zLow y) hr
  rw [he] at result
  have eq : zExt (zLow y) = y := by
    funext i
    by_cases hi : i.val≤D
    · simp [zExt,zLow,hi]
    · simpa [zExt,hi] using (hy i (by omega)).symm
  rwa [eq] at result

end Coverage
#print axioms Coverage.degree_in_hull_of_nhds
