import Barrier
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
open scoped BigOperators
namespace HiddenCoupling
noncomputable section
open Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

def pack (b : Finset I) : V I := fun i => (if i ∈ b then 1 else 0, 0)

theorem E_pack (b : Finset I) : E (pack b) = (b.card : ℝ) := by
  unfold E
  calc
    _ = ∑ i : I, if i ∈ b then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ b <;> simp [e, pack, hi]
    _ = b.card := by rw [← Finset.sum_filter]; simp

theorem E_pack_link (b : Finset I) (i : I) :
    E (addLink i (pack b)) ≤ (b.card : ℝ) + 1/4 := by
  rw [← E_pack b]
  unfold E
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have heq : (∑ j ∈ (Finset.univ : Finset I).erase i, e (addLink i (pack b)) j) =
    (∑ j ∈ (Finset.univ : Finset I).erase i, e (pack b) j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [e, addLink, (Finset.mem_erase.mp hj).1]
  rw [heq]
  by_cases h : i ∈ b <;> (simp [e, pack, addLink, h] <;> norm_num <;> linarith)

theorem decode (ρ : ℝ) (truth reply : V I) (B : ℝ) (j : I)
    (h : legal ρ truth reply) (hB : E truth ≤ B) (hρ : ρ^2 * B < (1:ℝ)/16)
    (hv : (truth j).2 = 0 ∨ (truth j).2 = 1/2) :
    (1/4 < (reply j).2) ↔ (truth j).2 = 1/2 := by
  have ht : e (diff reply truth) j ≤ E (diff reply truth) :=
    Finset.single_le_sum (fun i _ => e_nonneg _ i) (Finset.mem_univ j)
  have hu : ((reply j).2 - (truth j).2)^2 < (1:ℝ)/16 := by
    calc
      _ ≤ e (diff reply truth) j := by simp [e, diff, sq_nonneg]
      _ ≤ E (diff reply truth) := ht
      _ ≤ ρ^2 * E truth := h
      _ ≤ ρ^2 * B := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
      _ < _ := hρ
  have hv' : |(reply j).2 - (truth j).2| < (1:ℝ)/4 := by
    by_contra! hn
    have hh := mul_le_mul hn hn (by norm_num : 0 ≤ (1:ℝ)/4) (abs_nonneg ((reply j).2 - (truth j).2))
    rw [← pow_two |(reply j).2 - (truth j).2|, sq_abs] at hh
    nlinarith
  rcases hv with h0 | h1
  · rw [h0, sub_zero] at hv'
    have h2 := (abs_lt.mp hv').2
    constructor <;> intro hb <;> linarith
  · simp only [h1, iff_true]
    have h2 := (abs_lt.mp hv').1
    rw [h1] at h2
    exact (by linarith : (1:ℝ)/4 < (reply j).2)

theorem packed_null (ρ : ℝ) (b : Finset I) (y : V I) (j : I)
    (hρ : ρ^2 * ((b.card : ℝ) + 1/4) < (1:ℝ)/16)
    (h : legal ρ (pack b) y) : ¬ (1/4 < (y j).2) := by
  have hB : E (pack b) ≤ (b.card : ℝ) + 1/4 := by rw [E_pack]; linarith
  have hd := decode ρ (pack b) y _ j h hB hρ (Or.inl rfl)
  simpa [pack] using hd

theorem packed_link (ρ : ℝ) (b : Finset I) (y : V I) (i j : I)
    (hρ : ρ^2 * ((b.card : ℝ) + 1/4) < (1:ℝ)/16)
    (h : legal ρ (addLink i (pack b)) y) :
    (1/4 < (y j).2) ↔ j = i ∧ i ∈ b := by
  have hv : (addLink i (pack b) j).2 = if j = i ∧ i ∈ b then 1/2 else 0 := by
    by_cases hj : j = i <;> by_cases hi : i ∈ b <;> simp [addLink, pack, hj, hi]
  have hx : (addLink i (pack b) j).2 = 0 ∨ (addLink i (pack b) j).2 = 1/2 := by
    rw [hv]
    split <;> simp
  rw [decode ρ (addLink i (pack b)) y _ j h (E_pack_link b i) hρ hx, hv]
  split <;> simp_all

variable {K : Type*} [Fintype K] [DecidableEq K]

-- One probe for each block of any partition/cover satisfying the energy budget.
omit [Fintype K] [DecidableEq K] in
theorem covering_link (ρ : ℝ) (b : K → Finset I) (y : K → V I) (i j : I)
    (cover : ∃ k, i ∈ b k)
    (hρ : ∀ k, ρ^2 * (((b k).card : ℝ) + 1/4) < (1:ℝ)/16)
    (h : ∀ k, legal ρ (addLink i (pack (b k))) (y k)) :
    (∃ k, 1/4 < (y k j).2) ↔ j = i := by
  constructor
  · rintro ⟨k,hk⟩
    exact ((packed_link ρ _ _ i j (hρ k) (h k)).mp hk).1
  · intro hji
    obtain ⟨k,hk⟩ := cover
    exact ⟨k, (packed_link ρ _ _ i j (hρ k) (h k)).mpr ⟨hji,hk⟩⟩

end
end HiddenCoupling

namespace HiddenCoupling
open Classical
open scoped BigOperators
noncomputable section

abbrev Bits (n : ℕ) := Fin n → Bool

def prefixBlock (h l : ℕ) (k : Bits h) : Finset (Bits h × Bits l) :=
  Finset.univ.filter (fun i => i.1 = k)

theorem prefix_cover (h l : ℕ) (i : Bits h × Bits l) :
    ∃ k, i ∈ prefixBlock h l k :=
  ⟨i.1, by simp [prefixBlock]⟩

theorem prefix_product (h l : ℕ) (k : Bits h) (i : Bits h × Bits l) :
    pack (prefixBlock h l k) i = ((∏ d : Fin h, if i.1 d = k d then (1:ℝ) else 0), 0) := by
  by_cases hi : i.1 = k
  · simp [pack, prefixBlock, hi]
  · have hg : ∃ d, i.1 d ≠ k d := by
      by_contra ha
      push_neg at ha
      exact hi (funext ha)
    obtain ⟨d, hd⟩ := hg
    have hp : (∏ d : Fin h, if i.1 d = k d then (1:ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ d) (if_neg hd)
    simp [pack, prefixBlock, hi, hp]

theorem prefix_card (h l : ℕ) (k : Bits h) : (prefixBlock h l k).card = 2^l := by
  let e : Bits l ↪ Bits h × Bits l := ⟨fun z => (k,z), fun _ _ hh => congrArg Prod.snd hh⟩
  have he : prefixBlock h l k = Finset.univ.map e := by
    ext z
    simp [prefixBlock, Finset.mem_map, e, Prod.ext_iff, eq_comm]
  rw [he, Finset.card_map, Finset.card_univ]
  simp [Bits, Fintype.card_pi]

theorem product_setup (h l : ℕ) (ρ : ℝ) (i j : Bits h × Bits l)
    (y : Bits h → V (Bits h × Bits l))
    (hρ : ρ^2 * ((2:ℝ)^l + 1/4) < (1:ℝ)/16)
    (hy : ∀ k, legal ρ (addLink i (pack (prefixBlock h l k))) (y k)) :
    (∃ k, 1/4 < (y k j).2) ↔ j = i := by
  apply covering_link ρ (prefixBlock h l) y i j (prefix_cover h l i) _ hy
  intro k
  simpa [prefix_card] using hρ

end
end HiddenCoupling
