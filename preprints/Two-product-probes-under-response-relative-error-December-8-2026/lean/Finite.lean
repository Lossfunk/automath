import Product
import Mathlib.Algebra.Order.Floor.Ring

open scoped BigOperators
open Finset
namespace RelativeProbe

variable {I : Type*} [Fintype I]

noncomputable def applyRankOne (a : ℝ) (u x : V I) : V I := (a*(∑ i, u i*x i))•u

noncomputable def momentInput (q : ℕ) (t : ℝ) : V (Bits q) :=
  (WithLp.equiv 2 _).symm (moment (code q) t)

lemma momentInput_apply (q : ℕ) (t : ℝ) (i : Bits q) :
    momentInput q t i = prodVec q (powers q t) i := (product_moment q t i).symm

def basisFactors : (q : ℕ) → Bits q → Factors ℝ q
  | 0, _ => PUnit.unit
  | q+1, (b,i) => ((fun c => if c=b then 1 else 0), basisFactors q i)

lemma prodVec_basis (q : ℕ) (i j : Bits q) :
    prodVec q (basisFactors q i) j = if j=i then 1 else 0 := by
  induction q with
  | zero => cases i; cases j; simp [basisFactors,prodVec]
  | succ q ih =>
    change Bool × Bits q at i j
    obtain ⟨b,i⟩ := i
    obtain ⟨c,j⟩ := j
    have he : (((c,j) : Bits (q+1)) = (b,i)) ↔ c=b ∧ j=i := by
      constructor
      · intro h
        exact ⟨congrArg (fun z : Bool × Bits q => z.1) h,congrArg (fun z : Bool × Bits q => z.2) h⟩
      · rintro ⟨rfl,rfl⟩
        rfl
    by_cases h1 : c=b
    · by_cases h2 : j=i
      · rw [if_pos (he.mpr ⟨h1,h2⟩)]
        simp [basisFactors,prodVec,ih,h1,h2]
      · rw [if_neg (fun h => h2 (he.mp h).2)]
        simp [basisFactors,prodVec,ih,h1,h2]
    · rw [if_neg (fun h => h1 (he.mp h).1)]
      simp [basisFactors,prodVec,ih,h1]

lemma coordinate_axis_legal (q : ℕ) (i j : Bits q) :
    EuclideanSpace.single i (1:ℝ) j = prodVec q (basisFactors q i) j := by
  rw [prodVec_basis, EuclideanSpace.single_apply]

lemma matrix_on_axis [DecidableEq I] (a : ℝ) (u : V I) (i : I) :
    applyRankOne a u (EuclideanSpace.single i 1) = (a*u i)•u := by
  unfold applyRankOne
  congr 2
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [EuclideanSpace.single_apply,hj,hj.symm]
  · simp

lemma first_nonzero_count (q : ℕ) (u : V (Bits q)) (hu : ‖u‖=1)
    (T : Finset ℝ) : by classical exact
    (T.filter (fun t => ∑ i, u i*momentInput q t i=0)).card ≤ 2^q-1 := by
  classical
  have hne : ∃ i, u i ≠ 0 := by
    by_contra h
    push_neg at h
    have hnorm := norm_sq_sum u
    simp [h,hu] at hnorm
  exact bad_parameter_count (code q) (code_injective q) u hne (2^q-1)
    (fun i => Nat.le_sub_one_of_lt (code_lt q i)) T

lemma signed_certificate [DecidableEq I] (a c : ℝ) (ha : 0<a) (hc : c≠0) (u first : V I)
    (hu : ‖u‖=1) (hfirst : ‖first-c•u‖ ≤ ‖c•u‖/64)
    (reply : I → V I) (hreply : ∀ i, ‖reply i-applyRankOne a u (EuclideanSpace.single i 1)‖
      ≤ ‖applyRankOne a u (EuclideanSpace.single i 1)‖/64) :
    (∑ i : I, (normalized first i)^2) = 1 ∧
      (∑ i ∈ failureSet (normalized first) a reply, (normalized first i)^2) ≤ 1/16 := by
  have h0 : ‖c•u‖=|c| := by rw [norm_smul, Real.norm_eq_abs, hu,mul_one]
  rw [h0] at hfirst
  rcases lt_or_gt_of_ne hc with hn|hp
  · have he : |c|•(-u)=c•u := by rw [abs_of_neg hn,smul_neg,neg_smul,neg_neg]
    rw [← he] at hfirst
    apply two_query_certificate a |c| ha (abs_pos.mpr hc) (-u) first (by simp [hu])
      hfirst reply
    intro i
    have hs : (a * (-u) i) • (-u) = (a*u i)•u := by
      change (a * -(u i)) • (-u) = _
      rw [mul_neg,smul_neg,neg_smul,neg_neg]
    rw [hs, ← matrix_on_axis]
    exact hreply i
  · rw [abs_of_pos hp] at hfirst
    apply two_query_certificate a c ha hp u first hu hfirst reply
    intro i
    rw [← matrix_on_axis]
    exact hreply i

end RelativeProbe

open scoped BigOperators
open Finset
namespace RelativeProbe

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def floorMass (M : ℕ) (p : I → ℝ) (i : I) : ℕ := ⌊(M:ℝ)*p i⌋₊

noncomputable def dyadicCounts (M : ℕ) (p : I → ℝ) (i₀ i : I) : ℕ :=
  floorMass M p i + if i=i₀ then M-(∑ j, floorMass M p j) else 0

lemma floor_mass_le (M : ℕ) (p : I → ℝ) (hp : ∀ i,0≤p i) (h : ∑ i,p i=1) :
    ∑ i, floorMass M p i ≤ M := by
  have he : (∑ i, (floorMass M p i:ℝ)) ≤ M := by
    calc
      _ ≤ ∑ i, (M:ℝ)*p i := Finset.sum_le_sum
        fun i _ => Nat.floor_le (by have := hp i; positivity)
      _ = _ := by rw [← Finset.mul_sum,h,mul_one]
  exact_mod_cast he

lemma dyadic_sum (M : ℕ) (p : I → ℝ) (hp : ∀ i,0≤p i) (h : ∑ i,p i=1) (i₀ : I) :
    ∑ i, dyadicCounts M p i₀ i = M := by
  unfold dyadicCounts
  simp [Finset.sum_add_distrib, Nat.add_sub_of_le (floor_mass_le M p hp h)]

lemma dyadic_set_upper (M : ℕ) (p : I → ℝ) (hp : ∀ i,0≤p i) (h : ∑ i,p i=1)
    (i₀ : I) (B : Finset I) :
    (∑ i ∈ B, (dyadicCounts M p i₀ i : ℝ)) ≤ (M:ℝ)*(∑ i ∈ B,p i) + Fintype.card I := by
  have hlo : (M:ℝ) ≤ (∑ i,(floorMass M p i:ℝ)) + Fintype.card I := by
    calc
      _ = ∑ i, (M:ℝ)*p i := by rw [← Finset.mul_sum,h,mul_one]
      _ ≤ ∑ i, ((floorMass M p i:ℝ)+1) := Finset.sum_le_sum
        fun i _ => (Nat.lt_floor_add_one ((M:ℝ)*p i)).le
      _ = _ := by simp [Finset.sum_add_distrib]
  have hrest : ((M-∑ i, floorMass M p i : ℕ):ℝ) ≤ Fintype.card I := by
    rw [Nat.cast_sub (floor_mass_le M p hp h),Nat.cast_sum]
    linarith
  unfold dyadicCounts
  push_cast
  rw [Finset.sum_add_distrib]
  have hmain : (∑ i ∈ B,(floorMass M p i:ℝ)) ≤ (M:ℝ)*(∑ i ∈ B,p i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => Nat.floor_le (by have := hp i; positivity))
  have hrem : (∑ i ∈ B, ((if i=i₀ then M-∑ j, floorMass M p j else 0 : ℕ):ℝ))
      ≤ Fintype.card I := by
    calc
      _ ≤ ∑ i : I, ((if i=i₀ then M-∑ j, floorMass M p j else 0 : ℕ):ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        push_cast
        simpa using hrest
  exact add_le_add hmain (by push_cast at hrem; exact hrem)

def zeroIndex : (q : ℕ) → Bits q
  | 0 => ()
  | q+1 => (false,zeroIndex q)

noncomputable def secondCounts {q : ℕ} (first : V (Bits q)) (i : Bits q) : ℕ := by
  classical
  exact if first=0 then (if i=zeroIndex q then 32*2^q else 0)
    else dyadicCounts (32*2^q) (fun j => (normalized first j)^2) (zeroIndex q) i

lemma second_counts_sum {q : ℕ} (y : V (Bits q)) : ∑ i, secondCounts y i = 32*2^q := by
  classical
  by_cases h : y=0
  · simp [secondCounts,h]
  · simp only [secondCounts,if_neg h]
    apply dyadic_sum _ _ (fun _ => sq_nonneg _) _ _
    rw [← norm_sq_sum,normalize_unit y h]
    norm_num

lemma good_failure_count {q : ℕ} (a : ℝ) (ha : 0<a) (u first : V (Bits q)) (hu : ‖u‖=1)
    (c : ℝ) (hc : c≠0) (hfirst : ‖first-c•u‖ ≤ ‖c•u‖/64)
    (reply : Bits q → V (Bits q))
    (hreply : ∀ i, ‖reply i-applyRankOne a u (EuclideanSpace.single i 1)‖
      ≤ ‖applyRankOne a u (EuclideanSpace.single i 1)‖/64) :
    ∑ i ∈ failureSet (normalized first) a reply, secondCounts first i ≤ 3*2^q := by
  obtain ⟨h1,h2⟩ := signed_certificate a c ha hc u first hu hfirst reply hreply
  have hf : first ≠ 0 := by
    intro hz
    rw [hz] at h1
    simp [normalized] at h1
  have hmass := dyadic_set_upper (32*2^q) (fun i => (normalized first i)^2)
    (fun _ => sq_nonneg _) h1 (zeroIndex q) (failureSet (normalized first) a reply)
  have hstep : (∑ i ∈ failureSet (normalized first) a reply, (secondCounts first i : ℝ)) ≤
      3*(2:ℝ)^q := by
    simp only [secondCounts,if_neg hf]
    apply hmass.trans
    rw [cardinal_bits]
    push_cast
    have hp := mul_le_mul_of_nonneg_left h2 (show 0≤32*(2:ℝ)^q by positivity)
    linarith
  exact_mod_cast hstep

theorem two_product_calls (q : ℕ) (a : ℝ) (ha : 0<a) (u : V (Bits q)) (hu : ‖u‖=1)
    (T : Finset ℝ) (hT : 32*2^q ≤ T.card)
    (first : ℝ → V (Bits q)) (hfirst : ∀ t ∈ T,
      ‖first t-applyRankOne a u (momentInput q t)‖ ≤ ‖applyRankOne a u (momentInput q t)‖/64)
    (second : ℝ → Bits q → V (Bits q)) (hsecond : ∀ t ∈ T, ∀ i,
      ‖second t i-applyRankOne a u (EuclideanSpace.single i 1)‖
      ≤ ‖applyRankOne a u (EuclideanSpace.single i 1)‖/64) :
    8*(∑ t ∈ T, ∑ i ∈ failureSet (normalized (first t)) a (second t), secondCounts (first t) i)
      ≤ T.card*(32*2^q) := by
  classical
  let N : ℕ := 2^q
  let B := T.filter (fun t => ∑ i, u i * momentInput q t i=0)
  have hB : B.card ≤ N := (first_nonzero_count q u hu T).trans (Nat.sub_le ..)
  have hs :
      (∑ t ∈ T, ∑ i ∈ failureSet (normalized (first t)) a (second t), secondCounts (first t) i)
      ≤ T.card*(3*N)+B.card*(32*N) := by
    calc
      _ ≤ ∑ t ∈ T, ((3*N) + if t ∈ B then 32*N else 0) := by
        apply Finset.sum_le_sum
        intro t ht
        by_cases hh : t ∈ B
        · have he : (∑ i ∈ failureSet (normalized (first t)) a (second t), secondCounts (first t) i)
              ≤ 32*2^q := by
            rw [← second_counts_sum (first t)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
          simp only [if_pos hh]
          exact he.trans (Nat.le_add_left _ _)
        · have hh' : ∑ i, u i*momentInput q t i ≠ 0 := fun hn =>
            hh (Finset.mem_filter.mpr ⟨ht,hn⟩)
          simp only [if_neg hh,add_zero]
          apply good_failure_count a ha u (first t) hu (a*(∑ i, u i*momentInput q t i))
            (mul_ne_zero ha.ne' hh') (hfirst t ht) (second t) (hsecond t ht)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul, ← Finset.sum_filter]
        have hBT : B ⊆ T := Finset.filter_subset _ _
        have he : T.filter (fun t => t ∈ B) = B := by
          ext t
          exact ⟨fun ht => (Finset.mem_filter.mp ht).2,fun ht => Finset.mem_filter.mpr ⟨hBT ht,ht⟩⟩
        rw [he]
        simp [nsmul_eq_mul]
  have hbound : B.card*(32*N)≤T.card*N := by
    calc
      _ ≤ N*(32*N) := Nat.mul_le_mul_right _ hB
      _ = (32*N)*N := Nat.mul_comm _ _
      _ ≤ T.card*N := Nat.mul_le_mul_right _ hT
  have htot := hs.trans (Nat.add_le_add_left hbound _)
  have h8 := Nat.mul_le_mul_left 8 htot
  refine h8.trans_eq ?_
  change 8*(T.card*(3*N)+T.card*N) = T.card*(32*N)
  ring

noncomputable def seedParam (q : ℕ) (i : Fin (32*2^q)) : ℝ :=
  1+(i.val:ℝ)/(32*(2:ℝ)^q*(2:ℝ)^q)

noncomputable def seedGrid (q : ℕ) : Finset ℝ := by
  classical
  exact Finset.univ.image (seedParam q)

lemma seed_grid_size (q : ℕ) : (seedGrid q).card = 32*2^q := by
  classical
  apply (Finset.card_image_of_injective _ ?_).trans
  · simp
  · intro i j hij
    have he : (i.val:ℝ)/(32*(2:ℝ)^q*(2:ℝ)^q) =
        (j.val:ℝ)/(32*(2:ℝ)^q*(2:ℝ)^q) := add_left_cancel hij
    have hpos : 0 < (32:ℝ)*(2:ℝ)^q*(2:ℝ)^q := by positivity
    have hc := (div_left_inj' hpos.ne').mp he
    exact Fin.ext (Nat.cast_injective hc)

theorem finite_random_tape (q : ℕ) (a : ℝ) (ha : 0<a) (u : V (Bits q)) (hu : ‖u‖=1)
    (first : ℝ → V (Bits q)) (hfirst : ∀ t ∈ seedGrid q,
      ‖first t-applyRankOne a u (momentInput q t)‖ ≤ ‖applyRankOne a u (momentInput q t)‖/64)
    (second : ℝ → Bits q → V (Bits q)) (hsecond : ∀ t ∈ seedGrid q, ∀ i,
      ‖second t i-applyRankOne a u (EuclideanSpace.single i 1)‖
      ≤ ‖applyRankOne a u (EuclideanSpace.single i 1)‖/64) :
    8*(∑ t ∈ seedGrid q, ∑ i ∈ failureSet (normalized (first t)) a (second t), secondCounts (first t) i)
      ≤ (32*2^q)^2 := by
  have h := two_product_calls q a ha u hu (seedGrid q) (by rw [seed_grid_size])
    first hfirst second hsecond
  rw [seed_grid_size] at h
  simpa [pow_two] using h

#print axioms coordinate_axis_legal
#print axioms momentInput_apply
#print axioms two_product_calls
#print axioms finite_random_tape
end RelativeProbe
