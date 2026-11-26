import NearFull
import NearFullField
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

open Finset
open scoped BigOperators
namespace Unshardable
open PrescribedRS

def offsetInt : Fin 3 → ℤ := ![0,1,3]

def offset (n : ℕ) (i : Fin 3) : ZMod n := (offsetInt i : ZMod n)

theorem offset_bound (i : Fin 3) : 0 ≤ offsetInt i ∧ offsetInt i ≤ 3 := by
  fin_cases i <;> decide

theorem small_mod_injective {n : ℕ} (hn : 7 ≤ n) (a b : ℤ)
    (ha : -3 ≤ a ∧ a ≤ 3) (hb : -3 ≤ b ∧ b ≤ 3)
    (h : (a : ZMod n) = (b : ZMod n)) : a=b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp h
  have hab : (b-a).natAbs < (n : ℤ).natAbs := by omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hab
  omega

theorem offset_inj {n : ℕ} (hn : 7 ≤ n) : Function.Injective (offset n) := by
  intro i j h
  have H := small_mod_injective hn (offsetInt i) (offsetInt j)
    (by have := offset_bound i; omega) (by have := offset_bound j; omega) h
  exact (show Function.Injective offsetInt from by
    change ∀ i j : Fin 3, offsetInt i = offsetInt j → i=j
    decide) H

theorem diffs_unique {n : ℕ} (hn : 7 ≤ n) {a b c d : Fin 3}
    (hab : a ≠ b) (hcd : c ≠ d)
    (h : offset n a - offset n b = offset n c - offset n d) : a=c ∧ b=d := by
  have ha := offset_bound a
  have hb := offset_bound b
  have hc := offset_bound c
  have hd := offset_bound d
  have he := small_mod_injective hn (offsetInt a - offsetInt b) (offsetInt c - offsetInt d)
    (by omega) (by omega) (by simpa [offset] using h)
  exact (show ∀ a b c d : Fin 3, a≠b → c≠d →
    offsetInt a-offsetInt b=offsetInt c-offsetInt d → a=c ∧ b=d from by decide)
    a b c d hab hcd he

abbrev CyclicMessage (n : ℕ) := {z : ZMod n // z ≠ 0}

def cycleSets (n : ℕ) (i : CyclicMessage n) : Finset (ZMod n) :=
  Finset.univ.image (fun j : Fin 3 => (i : ZMod n)+offset n j)

def preIncidence (n : ℕ) (v : ZMod n) : Finset (ZMod n) :=
  Finset.univ.image (fun j : Fin 3 => v-offset n j)

theorem preIncidence_card {n : ℕ} (hn : 7 ≤ n) (v : ZMod n) :
    (preIncidence n v).card = 3 := by
  unfold preIncidence
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact offset_inj hn (sub_right_injective h)

theorem support_card {n : ℕ} (hn : 7 ≤ n) (i : CyclicMessage n) :
    (cycleSets n i).card = 3 := by
  unfold cycleSets
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact offset_inj hn (add_left_cancel h)

theorem translated_mem {n : ℕ} (v : ZMod n) (i : CyclicMessage n) :
    v ∈ cycleSets n i ↔ (i : ZMod n) ∈ preIncidence n v := by
  simp only [cycleSets, preIncidence, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a, (sub_eq_iff_eq_add).mpr h.symm⟩
  · rintro ⟨a,h⟩
    exact ⟨a, (sub_eq_iff_eq_add).mp h |>.symm⟩

theorem preIncidence_common {n : ℕ} (hn : 7 ≤ n) {v w u z : ZMod n} (hvw : v≠w)
    (huv : u∈preIncidence n v) (huw : u∈preIncidence n w)
    (hzv : z∈preIncidence n v) (hzw : z∈preIncidence n w) : u=z := by
  simp only [preIncidence,Finset.mem_image,Finset.mem_univ,true_and] at huv huw hzv hzw
  obtain ⟨a,ha⟩ := huv
  obtain ⟨b,hb⟩ := huw
  obtain ⟨c,hc⟩ := hzv
  obtain ⟨d,hd⟩ := hzw
  have hab : a≠b := by
    intro h
    subst b
    exact hvw (sub_left_inj.mp (ha.trans hb.symm))
  have hcd : c≠d := by
    intro h
    subst d
    exact hvw (sub_left_inj.mp (hc.trans hd.symm))
  have h₁ : offset n a - offset n b = v-w := by linear_combination -ha+hb
  have h₂ : offset n c - offset n d = v-w := by linear_combination -hc+hd
  have he := (diffs_unique hn hab hcd (h₁.trans h₂.symm)).1
  rw [he] at ha
  exact ha.symm.trans hc

#print axioms preIncidence_common
end Unshardable

namespace Unshardable
open PrescribedRS
open scoped BigOperators

def nonzeroEmbed (n : ℕ) : CyclicMessage n ↪ ZMod n :=
  Function.Embedding.subtype _

theorem mapped_incidence {n : ℕ} [NeZero n] (v : ZMod n) :
    (incidence (cycleSets n) v).map (nonzeroEmbed n) = (preIncidence n v).erase 0 := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,hi'⟩ := Finset.mem_map.mp h
    change (i : ZMod n) = j at hi'
    subst j
    exact Finset.mem_erase.mpr ⟨i.property, (translated_mem v i).mp (by
      simpa [incidence] using hi)⟩
  · intro h
    obtain ⟨hj,hh⟩ := Finset.mem_erase.mp h
    refine Finset.mem_map.mpr ⟨⟨j,hj⟩, ?_, rfl⟩
    unfold incidence
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (translated_mem v ⟨j,hj⟩).mpr hh⟩

theorem cyclic_degree {n : ℕ} [NeZero n] (hn : 7 ≤ n) (v : ZMod n) :
    degrees (cycleSets n) v = if 0 ∈ preIncidence n v then 2 else 3 := by
  unfold degrees
  rw [← Finset.card_map (f := nonzeroEmbed n), mapped_incidence]
  by_cases h : 0 ∈ preIncidence n v
  · rw [if_pos h, Finset.card_erase_of_mem h, preIncidence_card hn]
  · rw [if_neg h, Finset.erase_eq_of_not_mem h, preIncidence_card hn]

theorem cyclic_pair_inter {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    {v w : ZMod n} (hvw : v ≠ w) :
    (incidence (cycleSets n) v ∩ incidence (cycleSets n) w).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  simp only [Finset.mem_inter, incidence, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact Subtype.ext (preIncidence_common hn hvw ((translated_mem v i).mp hi.1)
    ((translated_mem w i).mp hi.2) ((translated_mem v j).mp hj.1)
    ((translated_mem w j).mp hj.2))

theorem cyclic_low_inter {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    {v w : ZMod n} (hvw : v ≠ w) (hv : 0 ∈ preIncidence n v) (hw : 0 ∈ preIncidence n w) :
    (incidence (cycleSets n) v ∩ incidence (cycleSets n) w) = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro i hi
  simp only [Finset.mem_inter, incidence, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact i.property (preIncidence_common hn hvw ((translated_mem v i).mp hi.1)
    ((translated_mem w i).mp hi.2) hv hw)

theorem cyclic_pair_coverage {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    (E : Finset (ZMod n)) (he : E.card=2) :
    4 ≤ (affected (cycleSets n) E).card := by
  obtain ⟨v,w,hvw,rfl⟩ := Finset.card_eq_two.mp he
  have hA : affected (cycleSets n) ({v,w} : Finset (ZMod n)) =
      incidence (cycleSets n) v ∪ incidence (cycleSets n) w := by
    simp [affected,Finset.biUnion_insert]
  rw [hA]
  have H := Finset.card_union_add_card_inter (incidence (cycleSets n) v) (incidence (cycleSets n) w)
  change _ + _ = degrees (cycleSets n) v + degrees (cycleSets n) w at H
  rw [cyclic_degree hn v, cyclic_degree hn w] at H
  have hI := cyclic_pair_inter hn hvw
  by_cases hv : 0 ∈ preIncidence n v <;> by_cases hw : 0 ∈ preIncidence n w
  · rw [cyclic_low_inter hn hvw hv hw] at H
    simp [hv,hw] at H
    omega
  · simp [hv,hw] at H
    omega
  · simp [hv,hw] at H
    omega
  · simp [hv,hw] at H
    omega

theorem cyclic_message_card (n : ℕ) [NeZero n] :
    Fintype.card (CyclicMessage n) = n-1 := by
  simp [CyclicMessage, ZMod.card]

#print axioms cyclic_pair_coverage
end Unshardable

namespace Unshardable

theorem four_with_one_redundant (p a n : ℕ) [Fact p.Prime] [NeZero n]
    (ha : 0<a) (hn : 7≤n) (hF : n≤p^a) :
    let K := GaloisField p (a*3)
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (CyclicMessage n→K) →ₗ[K] (ZMod n→K), Locality C 3 ∧ MDS C ∧ GapAt C 4 := by
  let K := GaloisField p (a*3)
  letI : Fintype K := Fintype.ofFinite _
  obtain ⟨C,hl,hm,hSmall,hM⟩ := prime_layout p a 3 ha (by decide)
    (M := CyclicMessage n) (V := ZMod n) (by simpa [ZMod.card] using hF) (by omega)
    (cycleSets n) (fun i => (support_card hn i).le)
    (nonzeroEmbed n) (nonzeroEmbed n).injective (by
      intro i
      refine Finset.mem_image.mpr ⟨0,Finset.mem_univ _,?_⟩
      have hz : offset n 0=0 := by simp [offset,offsetInt]
      change (i : ZMod n) + offset n 0 = i.val
      simp [hz])
  have hnC : Fintype.card (ZMod n) = Fintype.card (CyclicMessage n)+1 := by
    rw [cyclic_message_card,ZMod.card]
    omega
  exact ⟨C,hl,hm,gap_from_layout C (cycleSets n) 1 4 hnC hSmall hM (by
    intro E hE
    exact cyclic_pair_coverage hn E hE)⟩

#print axioms four_with_one_redundant
end Unshardable
