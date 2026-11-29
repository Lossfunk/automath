import Cube31Slim
import GeneralThreeReads
import Mathlib.Data.Finset.Sort

open Finset
open scoped BigOperators
namespace Unshardable
namespace Cube31

theorem local_cover (E : Finset (Fin 31)) (hE : E.card ≤ 4) :
    2 * E.card ≤ (affected support E).card := by
  have he := E.sort_toFinset (· ≤ ·)
  have hs := E.sort_sorted_lt
  have hn : (E.sort (· ≤ ·)).length = E.card := Finset.length_sort _
  cases h : E.sort (· ≤ ·) with
  | nil =>
    rw [h] at hn
    simp at hn
    simp [← hn]
  | cons a L =>
    cases L with
    | nil =>
      simp [h] at hn he
      simpa [← hn, ← he, affected, inc_eq] using one a
    | cons b L =>
      have hab : a < b := by
        rw [h] at hs
        exact (List.pairwise_cons.mp hs).1 b (by simp)
      cases L with
      | nil =>
        simp [h] at hn he
        have hc : E.card = 2 := hn.symm
        rw [hc]
        simpa [← he, affected, Finset.biUnion_insert, inc_eq, Finset.union_comm] using two a b hab
      | cons c L =>
        have hbc : b < c := by
          rw [h] at hs
          exact (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
        cases L with
        | nil =>
          simp [h] at hn he
          have hc : E.card = 3 := hn.symm
          rw [hc]
          simpa [← he, affected, Finset.biUnion_insert, inc_eq,
            Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using three a b c hab hbc
        | cons d L =>
          have hcd : c < d := by
            rw [h] at hs
            exact (List.pairwise_cons.mp (List.pairwise_cons.mp
              (List.pairwise_cons.mp hs).2).2).1 d (by simp)
          cases L with
          | nil =>
            simp [h] at hn he
            have hc : E.card = 4 := hn.symm
            rw [hc]
            simpa [← he, affected, Finset.biUnion_insert, inc_eq,
              Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using four a b c d hab hbc hcd
          | cons e L =>
            simp [h] at hn
            omega

def slice {α : Type*} [DecidableEq α] (E : Finset (Fin 3 × α)) (g : Fin 3) : Finset α :=
  (E.filter fun z => z.1 = g).image Prod.snd

theorem mem_slice {α : Type*} [DecidableEq α] (E : Finset (Fin 3 × α)) (g : Fin 3) (a : α) :
    a ∈ slice E g ↔ (g, a) ∈ E := by
  simp only [slice, Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨i,j⟩,⟨hj,rfl⟩,rfl⟩
    exact hj
  · intro h
    exact ⟨(g,a),⟨h,rfl⟩,rfl⟩

def emb {α : Type*} (g : Fin 3) : α ↪ Fin 3 × α :=
  ⟨fun a => (g,a),fun _ _ h => congrArg Prod.snd h⟩

theorem card_slices {α : Type*} [DecidableEq α] (E : Finset (Fin 3 × α)) :
    E.card = ∑ g : Fin 3, (slice E g).card := by
  classical
  let S := fun g : Fin 3 => (slice E g).map (emb g)
  have hm (g : Fin 3) (i : Fin 3 × α) : i ∈ S g ↔ i ∈ E ∧ i.1 = g := by
    rcases i with ⟨i,j⟩
    simp only [S,Finset.mem_map,mem_slice,emb,Function.Embedding.coeFn_mk,Prod.mk.injEq]
    constructor
    · rintro ⟨b,hb,rfl,rfl⟩
      exact ⟨hb,rfl⟩
    · rintro ⟨hj,rfl⟩
      exact ⟨j,hj,rfl,rfl⟩
  have hE : E = Finset.univ.biUnion S := by
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,hm]
    exact ⟨fun h => ⟨x.1,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩
  have hd : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint S := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    exact hij (((hm i x).mp hi).2.symm.trans ((hm j x).mp hj).2)
  conv_lhs => rw [hE,Finset.card_biUnion hd]
  simp [S]

def productSupport (i : Fin 3 × Fin 30) : Finset (Fin 3 × Fin 31) :=
  (support i.2).map (emb i.1)

def productPivot (i : Fin 3 × Fin 30) : Fin 3 × Fin 31 := (i.1,pivot i.2)

theorem product_pivot_inj : Function.Injective productPivot := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  change (i,pivot j) = (a,pivot b) at h
  have hf : i=a := congrArg (fun x : Fin 3 × Fin 31 => x.1) h
  have hs : pivot j = pivot b := congrArg (fun x : Fin 3 × Fin 31 => x.2) h
  exact Prod.ext hf (pivot_inj hs)

theorem affected_slice (E : Finset (Fin 3 × Fin 31)) (g : Fin 3) :
    slice (affected productSupport E) g = affected support (slice E g) := by
  ext i
  rw [mem_slice]
  constructor
  · intro h
    obtain ⟨⟨j,v⟩,hv,ha0⟩ := (mem_affected productSupport E (g,i)).mp h
    change (j,v) ∈ (support i).map (emb g) at ha0
    obtain ⟨a,haLocal,he⟩ := Finset.mem_map.mp ha0
    change (g,a) = (j,v) at he
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    exact (mem_affected support (slice E g) i).mpr ⟨a,(mem_slice E g a).mpr hv,haLocal⟩
  · intro h
    obtain ⟨a,ha,hi⟩ := (mem_affected support (slice E g) i).mp h
    exact (mem_affected productSupport E (g,i)).mpr
      ⟨(g,a),(mem_slice E g a).mp ha,Finset.mem_map.mpr ⟨a,hi,rfl⟩⟩

theorem product_cover (E : Finset (Fin 3 × Fin 31)) (hE : E.card = 4) :
    8 ≤ (affected productSupport E).card := by
  have hs := card_slices E
  have ho := card_slices (affected productSupport E)
  simp only [affected_slice] at ho
  have heach (g : Fin 3) : (slice E g).card ≤ 4 := by
    have HH := Finset.single_le_sum (f := fun g => (slice E g).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
    exact HH.trans_eq (hs.symm.trans hE)
  have H := Finset.sum_le_sum (s := Finset.univ)
    (fun g _ => local_cover (slice E g) (heach g))
  rw [← Finset.mul_sum] at H
  omega

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem eighty_nine_survivors_hide_eight :
    let K := GaloisField 2 21
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : ((Fin 3 × Fin 30) → K) →ₗ[K] ((Fin 3 × Fin 31) → K),
      Locality C 3 ∧ MDS C ∧ GapAt C 8 := by
  let K := GaloisField 2 21
  letI : Fintype K := Fintype.ofFinite _
  obtain ⟨C,hl,hm,hS,hM⟩ := prime_layout 2 7 3 (by decide) (by decide)
    (M := Fin 3 × Fin 30) (V := Fin 3 × Fin 31) (by simp) (by decide)
    productSupport (by intro i; simpa [productSupport] using support_size i.2)
    productPivot product_pivot_inj (by
      intro i
      exact Finset.mem_map.mpr ⟨pivot i.2,pivot_mem i.2,rfl⟩)
  refine ⟨C,hl,hm,gap_from_layout C productSupport 3 8 (by simp) hS hM ?_⟩
  exact product_cover

theorem exact_eight_at_length_ninety_three :
    let K := GaloisField 2 21
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : ((Fin 3 × Fin 30) → K) →ₗ[K] ((Fin 3 × Fin 31) → K),
      Locality C 3 ∧ MDS C ∧ GapAt C 8 ∧ ¬ GapAt C 9 := by
  let K := GaloisField 2 21
  letI : Fintype K := Fintype.ofFinite _
  obtain ⟨C,hl,hm,hg⟩ := eighty_nine_survivors_hide_eight
  refine ⟨C,hl,hm,hg,?_⟩
  intro h9
  have hK : 1 < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 21 (by decide)]
    decide
  have HH := near_full_gap C 3 3 9 (by simp) hl (by simp)
    (by decide) (by decide) hK h9
  norm_num at HH

#print axioms exact_eight_at_length_ninety_three
#print axioms eighty_nine_survivors_hide_eight
end Cube31
end Unshardable
