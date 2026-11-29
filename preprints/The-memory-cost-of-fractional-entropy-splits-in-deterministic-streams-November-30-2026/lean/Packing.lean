import Lower
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Lemmas

namespace FractionalSplits
open scoped BigOperators
noncomputable section
open Classical

def ball (d : ℕ) (x : Bits d) : Finset (Bits d) :=
  Finset.univ.filter (fun y => hammingDist x y < 2*d)

lemma weight_sum (d : ℕ) (x : Bits d) :
    (∑ y : Bits d, (1/2:ℚ)^(hammingDist x y)) = (3/2:ℚ)^(8*d) := by
  let f (i : Fin (8*d)) (b : Bool) : ℚ := if x i = b then 1 else 1/2
  have hp (y : Bits d) : (∏ i, f i (y i)) = (1/2:ℚ)^(hammingDist x y) := by
    unfold hammingDist
    rw [← Finset.prod_const]
    change (∏ i, f i (y i)) = ∏ i ∈ Finset.univ.filter (fun i => x i ≠ y i), (1/2:ℚ)
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases he : x i = y i <;> simp [f,he]
  simp_rw [← hp]
  rw [← Fintype.prod_sum]
  have hu (i : Fin (8*d)) : (∑ b : Bool, f i b) = 3/2 := by
    unfold f
    cases x i <;> norm_num [Fintype.sum_bool]
  simp only [hu,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma ball_size (d : ℕ) (x : Bits d) : (ball d x).card ≤ 2^(7*d) := by
  have half : (0:ℚ) ≤ 1/2 := by norm_num
  have hq : (0:ℚ) < (1/2)^(2*d) := by positivity
  have h1 : (∑ _ ∈ ball d x, (1/2:ℚ)^(2*d)) ≤ ∑ y ∈ ball d x, (1/2:ℚ)^(hammingDist x y) := by
    apply Finset.sum_le_sum
    intro y hy
    exact (pow_lt_pow_right_of_lt_one₀ (by norm_num : (0:ℚ) < 1/2)
      (by norm_num : (1/2:ℚ) < 1) (Finset.mem_filter.mp hy).2).le
  have h2 : (∑ y ∈ ball d x, (1/2:ℚ)^(hammingDist x y)) ≤
      ∑ y : Bits d, (1/2:ℚ)^(hammingDist x y) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have h3 := h1.trans h2
  simp only [Finset.sum_const,nsmul_eq_mul,weight_sum] at h3
  have h4 := (le_div_iff₀ hq).mpr h3
  have h5 : ((ball d x).card:ℚ) ≤ (2:ℚ)^(7*d) := by
    apply h4.trans
    rw [pow_mul (3/2:ℚ),pow_mul (1/2:ℚ),←div_pow,pow_mul (2:ℚ)]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact_mod_cast h5

def farSet (d : ℕ) (s : Finset (Bits d)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*d ≤ hammingDist x y

/-- Standard greedy packing, with the elementary ball bound written
out here to give a fully checked exponential-size preState family. -/
theorem exponential_code (d : ℕ) (hd : 0 < d) :
    ∃ code : Finset (Bits d), 2^d ≤ code.card ∧ farSet d code := by
  let coll := (Finset.univ : Finset (Bits d)).powerset.filter (farSet d)
  have hempty : ∅ ∈ coll := by simp [coll,farSet]
  obtain ⟨code,hcode,hm⟩ := Finset.exists_max_image coll Finset.card ⟨∅,hempty⟩
  have hfar := (Finset.mem_filter.mp hcode).2
  have cover : ∀ y : Bits d, ∃ x ∈ code, y ∈ ball d x := by
    intro y
    by_contra! hn
    have hnot : y ∉ code := by
      intro hy
      have hy' := hn y hy
      simp [ball, hammingDist_self, Nat.mul_pos (by decide : 0 < 2) hd] at hy'
    have hb (x : Bits d) (hx : x ∈ code) : 2*d ≤ hammingDist x y := by
      have hb' := hn x hx
      simpa [ball] using hb'
    have hp : insert y code ∈ coll := by
      have hh : farSet d (insert y code) := by
        intro x hx z hz hne
        rcases Finset.mem_insert.mp hx with hxy|hx
        · rcases Finset.mem_insert.mp hz with hzy|hz
          · exact False.elim (hne (hxy.trans hzy.symm))
          · rw [hxy,hammingDist_comm]
            exact hb z hz
        · rcases Finset.mem_insert.mp hz with hzy|hz
          · rw [hzy]
            exact hb x hx
          · exact hfar x hx z hz hne
      simp [coll,hh]
    have hz := hm (insert y code) hp
    rw [Finset.card_insert_of_not_mem hnot] at hz
    omega
  have hc : code.biUnion (ball d) = Finset.univ := by
    ext y
    exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_biUnion.mpr (cover y)⟩
  have hbound : 2^(8*d) ≤ code.card * 2^(7*d) := by
    calc
      _ = (code.biUnion (ball d)).card := by
        rw [hc,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
      _ ≤ ∑ x ∈ code, (ball d x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ code, 2^(7*d) := Finset.sum_le_sum (fun x _ => ball_size d x)
      _ = _ := by simp
  have he : 8*d = d+7*d := by omega
  rw [he,pow_add] at hbound
  exact ⟨code, Nat.le_of_mul_le_mul_right hbound (by positivity),hfar⟩

theorem memory_lower (d : ℕ) {State : Type*} [Fintype State] {α ε : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hα' : α ≤ 1)
    (hε : ε < (2/45)*α*(Real.log 2)*(Real.log (30*(d:ℝ)))^(α-1))
    (preState : Bits d → State) (finish : State → Bits d → Bool)
    (good : ∀ x y c, loss d α x y (finish (preState x) y) ≤ loss d α x y c + ε) :
    2^d ≤ Fintype.card State := by
  obtain ⟨C,hc,hfar⟩ := exponential_code d hd
  have h := state_injection d hd hα hα' hε C hfar preState finish (by
    intro x _ y _ c
    exact good x y c)
  have hi : Function.Injective (fun x : C => preState x.val) := by
    intro x y hxy
    exact Subtype.ext (h x.property y.property hxy)
  exact hc.trans (by simpa using Fintype.card_le_of_injective _ hi)

#print axioms memory_lower
end
end FractionalSplits
