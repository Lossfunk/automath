import Coupling

open Polynomial Finset ToeplitzResidues
open scoped Polynomial BigOperators Matrix
namespace ModularToeplitz
variable {F : Type*} [Field F]

def locFiber (S : Finset ℕ) {e P : ℕ} (i : Fin e × Fin P) :=
  S.filter (fun t => t%e=i.1.val ∧ t%P=i.2.val)

noncomputable def locLin (S : Finset ℕ) {e P : ℕ} (L : ℕ) (i : Fin e × Fin P) :
    (locFiber S i → F) →ₗ[F] (Fin L → F) :=
  (Matrix.of (fun (b : Fin L) (t : locFiber S i) => ((t.val/P).choose b.val : F))).mulVecLin

noncomputable def parameterLin {P L : ℕ} (i : Fin P) : (Fin L → F) →ₗ[F] (Fin L → F) where
  toFun g b := ∑ c : Fin P, (c.val.choose i.val : F)*(-1 : F)^(c.val-i.val)*jetTarget g b c
  map_add' g h := by
    ext b
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hs : L*(P-1) ≤ b.val*P+c.val ∧ b.val*P+c.val < L*P
    · simp [jetTarget,hs,mul_add]
    · simp [jetTarget,hs]
  map_smul' z g := by
    ext b
    change _ = z * _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hs : L*(P-1) ≤ b.val*P+c.val ∧ b.val*P+c.val < L*P
    · simp [jetTarget,hs]; ring
    · simp [jetTarget,hs]

def fromPacked {S : Finset ℕ} {e P : ℕ} (he : 0<e) (hP : 0<P)
    (v : ∀ i : Fin e × Fin P, locFiber S i → F) (t : ℕ) : F :=
  if ht : t∈S then
    v (⟨t%e,Nat.mod_lt _ he⟩,⟨t%P,Nat.mod_lt _ hP⟩) ⟨t,mem_filter.mpr ⟨ht,rfl,rfl⟩⟩
  else 0

lemma fromPacked_at {S : Finset ℕ} {e P : ℕ} (he : 0<e) (hP : 0<P)
    (v : ∀ i : Fin e × Fin P, locFiber S i → F) (i : Fin e × Fin P) (t : locFiber S i) :
    fromPacked he hP v t.val = v i t := by
  obtain ⟨⟨r,hr⟩,⟨a,ha⟩⟩ := i
  obtain ⟨t,ht⟩ := t
  obtain ⟨hs,h₁,h₂⟩ := mem_filter.mp ht
  change t%e=r at h₁
  change t%P=a at h₂
  subst r; subst a
  exact dif_pos hs

lemma locLin_eq {S : Finset ℕ} {e P L : ℕ} (he : 0<e) (hP : 0<P)
    (v : ∀ i : Fin e × Fin P, locFiber S i → F) (i : Fin e × Fin P) (b : Fin L) :
    locLin S L i (v i) b = localMoment S (fromPacked he hP v) e i.1.val b.val i.2 := by
  simp only [locLin,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply]
  change _ = ∑ t ∈ locFiber S i, ((t/P).choose b.val : F)*fromPacked he hP v t
  rw [← Finset.sum_coe_sort (locFiber S i) (fun t => ((t/P).choose b.val : F)*fromPacked he hP v t)]
  exact Finset.sum_congr rfl (fun t _ => by rw [fromPacked_at])

lemma param_eq {p : ℕ} [Fact p.Prime] [CharP F p]
    (S : Finset ℕ) (v : ℕ → F) (e a L : ℕ) (he : 0<e) (g : Fin L → F)
    (h : ∀ r<e, ∀ b : Fin L, ∀ i : Fin (p^a),
      localMoment S v e r b.val i = parameterLin i g b) (s : Fin L) :
    g s = residueSum S id (fun t => (t.choose (L*(p^a-1)+s.val) : F)*v t) e 0 := by
  let P := p^a
  have hP : 0<P := pow_pos (Fact.out : p.Prime).pos _
  have hLP : L*P=L*(P-1)+L := by
    have hp : P-1+1=P := by omega
    conv_lhs => rw [← hp]
    rw [Nat.mul_add,Nat.mul_one]
  let j := L*(P-1)+s.val
  have hj : j<L*P := by dsimp [j]; omega
  let b : Fin L := ⟨j/P,(Nat.div_lt_iff_lt_mul hP).mpr hj⟩
  let c : Fin P := ⟨j%P,Nat.mod_lt _ hP⟩
  have hb : b.val*P+c.val=j := by simpa [b,c,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div j P
  have hsum := (pascal_eq_iff_inverse hP _ _).mpr (h 0 he b) c
  rw [← split_residueSum] at hsum
  change residueSum S id (fun t => (t.choose (b.val*P+c.val) : F)*v t) e 0 =
    jetTarget g b c at hsum
  have hz : L*(P-1) ≤ b.val*P+c.val ∧ b.val*P+c.val<L*P := by
    rw [hb]; exact ⟨Nat.le_add_right ..,hj⟩
  rw [jetTarget,dif_pos hz] at hsum
  have hs : (⟨b.val*P+c.val-L*(P-1), by rw [hb]; dsimp [j]; omega⟩ : Fin L) = s := by
    apply Fin.ext
    change b.val*P+c.val-L*(P-1)=s.val
    rw [hb]
    dsimp [j]
    omega
  rw [hs,hb] at hsum
  exact hsum.symm


noncomputable def revLin (C : ℕ) : (Fin C → F) →ₗ[F] F[X] where
  toFun := reversedInput
  map_add' u v := by
    simp only [reversedInput, Pi.add_apply, monomial_add, Finset.sum_add_distrib]
  map_smul' a u := by
    rw [reversedInput,reversedInput,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ext j
    simp [coeff_monomial,coeff_smul,mul_ite]

abbrev locSpaces (F : Type*) (S : Finset ℕ) (e P : ℕ) :=
  ∀ i : Fin e × Fin P, locFiber S i → F

noncomputable def polyPack (S : Finset ℕ) (e P : ℕ) : F[X] →ₗ[F] locSpaces F S e P where
  toFun Q _ t := Q.coeff t.val
  map_add' _ _ := by ext i t; simp [coeff_add]
  map_smul' _ _ := by ext i t; simp [coeff_smul]

noncomputable def polyParam (S : Finset ℕ) (e P L : ℕ) : F[X] →ₗ[F] (Fin L → F) where
  toFun Q s := residueSum S id (fun t => (t.choose (L*(P-1)+s.val) : F)*Q.coeff t) e 0
  map_add' U V := by
    ext s
    simp only [Pi.add_apply,residueSum,← Finset.sum_filter,coeff_add,mul_add,Finset.sum_add_distrib]
  map_smul' z Q := by
    ext s
    simp only [residueSum, Pi.smul_apply, RingHom.id_apply, coeff_smul, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : id i % e = 0 <;> simp only [hi,if_true,if_false,mul_zero] <;> ring

lemma unpack_polyPack {S : Finset ℕ} {e P : ℕ} (he : 0<e) (hP : 0<P)
    (Q : F[X]) {t : ℕ} (ht : t∈S) :
    fromPacked he hP (polyPack S e P Q) t = Q.coeff t := by
  simp only [fromPacked,dif_pos ht]
  rfl

lemma local_eq_polyPack {p : ℕ} [Fact p.Prime] [CharP F p]
    (e a L R C c : ℕ) (he : 0<e) (hn : (e:F) ≠ 0) (hR : R≤c+C)
    (u : Fin C → F) (hu : toeplitz (R:=R) ((geom (e*p^a))^L) c *ᵥ u=0) :
    let Q := ((geom (e*p^a))^L * reversedInput u : F[X])
    let S := positions (e*p^a) L R C c
    (polyPack S e (p^a) Q, polyParam S e (p^a) L Q) ∈
      LinearMap.ker (jointMap (locLin (F:=F) S L) (fun i => parameterLin i.2)) := by
  let P := p^a
  let S := positions (e*P) L R C c
  let Q : F[X] := (geom (e*P))^L*reversedInput u
  let v := polyPack (F:=F) S e P Q
  let g := polyParam (F:=F) S e P L Q
  have hP : 0<P := pow_pos (Fact.out : p.Prime).pos _
  change (v,g) ∈ _
  have hQ : outsidePoly (e*P) L R C c (fromPacked he hP v) = Q := by
    change _ = (geom (e*P))^L*reversedInput u
    rw [← reconstructed_support (Nat.mul_pos he hP) L R C c hR u hu]
    simp only [outsidePoly, unfolded]
    exact Finset.sum_congr rfl (fun t ht => by rw [unpack_polyPack he hP Q ht])
  have hV : (geom (e*P))^L ∣ outsidePoly (e*P) L R C c (fromPacked he hP v) :=
    ⟨reversedInput u,hQ⟩
  have hm := (geometric_power_dvd_iff_modular_moments S id (fromPacked he hP v) e a L he hn).mp hV
  obtain ⟨g',hg'⟩ := (modular_moments_iff_local_systems S (fromPacked he hP v) e a L he).mp hm
  have htag : g'=g := by
    funext s
    rw [param_eq S (fromPacked he hP v) e a L he g' hg' s]
    change _ = residueSum S id (fun t => (t.choose (L*(P-1)+s.val) : F)*Q.coeff t) e 0
    unfold residueSum
    apply Finset.sum_congr rfl
    intro t ht
    have h₀ : fromPacked he hP v t = Q.coeff t := unpack_polyPack he hP Q ht
    simpa only [P, h₀]
  rw [← htag]
  apply (jointMap_ker_iff _ _ _).mpr
  intro i
  funext b
  rw [locLin_eq he hP]
  exact hg' i.1.val i.1.isLt b i.2

noncomputable def modularEncode {p : ℕ} [Fact p.Prime] [CharP F p]
    (e a L R C c : ℕ) (he : 0<e) (hn : (e:F) ≠ 0) (hR : R≤c+C) :
    let D := e*p^a
    let S := positions D L R C c
    LinearMap.ker (Matrix.mulVecLin (toeplitz (R:=R) (C:=C) ((geom D : F[X])^L) c)) →ₗ[F]
      LinearMap.ker (jointMap (locLin (F:=F) S L) (fun i : Fin e × Fin (p^a) => parameterLin i.2)) := by
  intro D S
  let f := (LinearMap.mulLeft F ((geom D : F[X])^L)).comp (revLin C)
  let h := ((polyPack S e (p^a)).prod (polyParam S e (p^a) L)).comp f
  refine (h.comp (Submodule.subtype _)).codRestrict _ (fun u => ?_)
  exact local_eq_polyPack e a L R C c he hn hR u.val (LinearMap.mem_ker.mp u.property)

lemma modularEncode_bijective {p : ℕ} [Fact p.Prime] [CharP F p]
    (e a L R C c : ℕ) (he : 0<e) (hn : (e:F) ≠ 0) (hR : R≤c+C) :
    Function.Bijective (modularEncode (p:=p) e a L R C c he hn hR) := by
  let P := p^a
  let S := positions (e*P) L R C c
  let enc := modularEncode (p:=p) e a L R C c he hn hR
  have hP : 0<P := pow_pos (Fact.out : p.Prime).pos _
  have hD : 0<e*P := Nat.mul_pos he hP
  have hp : ((geom (e*P) : F[X])^L) ≠ 0 :=
    pow_ne_zero _ (monic_geom_sum_X hD.ne').ne_zero
  have hrec (u : Fin C → F) (hu : toeplitz (R:=R) ((geom (e*P))^L) c *ᵥ u=0) :
      outsidePoly (e*P) L R C c
        (fromPacked he hP (polyPack S e P ((geom (e*P))^L*reversedInput u))) =
          (geom (e*P))^L*reversedInput u := by
    calc
      _ = outsidePoly (e*P) L R C c (fun t => ((geom (e*P))^L*reversedInput u).coeff t) := by
        simp only [outsidePoly,unfolded]
        exact Finset.sum_congr rfl (fun t ht => by rw [unpack_polyPack he hP _ ht])
      _ = _ := reconstructed_support hD L R C c hR u hu
  constructor
  · intro u w H
    have hb := congrArg (fun y => y.val.1) H
    change polyPack S e P ((geom (e*P))^L*reversedInput u.val) =
      polyPack S e P ((geom (e*P))^L*reversedInput w.val) at hb
    have hu := hrec u.val (LinearMap.mem_ker.mp u.property)
    have hw := hrec w.val (LinearMap.mem_ker.mp w.property)
    rw [hb,hw] at hu
    exact Subtype.ext (reversedInput_injective (mul_left_cancel₀ hp hu.symm))
  · intro y
    let v := y.val.1
    let g := y.val.2
    let x : ℕ → F := fromPacked he hP v
    have hsys (r : ℕ) (hr : r<e) (b : Fin L) (i : Fin P) :
        localMoment S x e r b.val i = parameterLin i g b := by
      let j : Fin e × Fin P := (⟨r,hr⟩,i)
      exact (locLin_eq he hP v j b).symm.trans
        (congrFun ((jointMap_ker_iff _ _ _).mp y.property j) b)
    have ht := (modular_moments_iff_local_systems S x e a L he).mpr ⟨g,hsys⟩
    obtain ⟨u,⟨hu,hQ⟩,_⟩ := (toeplitz_kernel_iff_modular_moments e a L R C c he hn hR x).mp ht
    refine ⟨⟨u,LinearMap.mem_ker.mpr hu⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change polyPack S e P ((geom (e*P))^L*reversedInput u) = v
      funext i t
      change ((geom (e*P))^L*reversedInput u).coeff t.val = v i t
      rw [← hQ, coeff_outsidePoly, if_pos (mem_filter.mp t.property).1]
      exact fromPacked_at he hP v i t
    · change polyParam S e P L ((geom (e*P))^L*reversedInput u) = g
      funext s
      rw [param_eq S x e a L he g hsys s, ← hQ]
      unfold polyParam
      simp only [LinearMap.coe_mk,AddHom.coe_mk,residueSum]
      apply Finset.sum_congr rfl
      intro t ht'
      rw [coeff_outsidePoly, if_pos (show t∈positions (e*p^a) L R C c from ht')]

/-- Exact modular nullity in terms of local Pascal systems, each with L rows,
and a compatibility space of dimension at most L. -/
theorem modular_nullity {p : ℕ} [Fact p.Prime] [CharP F p]
    (e a L R C c : ℕ) (he : 0<e) (hn : (e:F) ≠ 0) (hR : R≤c+C) :
    let D := e*p^a
    let S := positions D L R C c
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin
      (toeplitz (R:=R) (C:=C) ((geom D : F[X])^L) c))) =
    (∑ i : Fin e × Fin (p^a), Module.finrank F (LinearMap.ker (locLin (F:=F) S L i))) +
      Module.finrank F (compatible (locLin (F:=F) S L) (fun i : Fin e × Fin (p^a) => parameterLin i.2)) := by
  intro D S
  exact (LinearEquiv.ofBijective _ (modularEncode_bijective (p:=p) e a L R C c he hn hR)).finrank_eq.trans
    (joint_nullity _ _)

#print axioms param_eq
#print axioms modular_nullity
end ModularToeplitz
