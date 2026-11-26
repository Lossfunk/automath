import LowDegree
import Final

open Finset
open scoped BigOperators
namespace Unshardable
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V]
variable [DecidableEq A] [DecidableEq M] [DecidableEq V]

theorem cheap_ball_volume (w : V→ℕ) (q l b R : ℕ) (hR : b*l≤R) :
    (∑ i ∈ Finset.range (b+1), ((cheap w l).card.choose i) * (q-1)^i) ≤ volume q w R := by
  classical
  let L := cheap w l
  let P := L.powerset.filter (fun S => S.card≤b)
  have hsub : P ⊆ allowed w R := by
    intro S hS
    obtain ⟨hmem,hcard⟩ := Finset.mem_filter.mp hS
    have hs : S⊆L := Finset.mem_powerset.mp hmem
    have H : ∑ v∈S,w v≤S.card*l := by
      calc
        _ ≤ ∑ _v∈S,l := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp (hs hv)).2)
        _ = _ := by simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (H.trans (Nat.mul_le_mul_right l hcard)).trans hR⟩
  have hp (i : ℕ) (hi : i∈Finset.range (b+1)) :
      P.filter (fun S => S.card=i)=L.powersetCard i := by
    ext S
    have hi' : i≤b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [P,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hS,_⟩,hc⟩ => ⟨hS,hc⟩,fun ⟨hS,hc⟩ => ⟨⟨hS,by simpa [hc] using hi'⟩,hc⟩⟩
  have hb : ∑ S∈P,(q-1)^S.card =
      ∑ i∈Finset.range (b+1), L.card.choose i * (q-1)^i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g:=Finset.card) (t:=Finset.range (b+1))
      (fun S h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hp i hi]
    rw [Finset.sum_congr rfl (g:=fun _ => (q-1)^i)
      (fun S hs => by rw [(Finset.mem_powersetCard.mp hs).2])]
    simp [Finset.card_powersetCard]
  rw [← hb]
  exact Finset.sum_le_sum_of_subset hsub

theorem hamming_layers_packing (C : (M→A) → V→A) (D : M→Finset V) (l b s : ℕ)
    (hA : 1<Fintype.card A) (hD : ∀ i, Determines C (D i) i)
    (hS : GapAt C s) (hR : 2*(b*l)<s) :
    (∑ i∈Finset.range (b+1), ((cheap (degrees D) l).card.choose i) * (Fintype.card A-1)^i) ≤
      (Fintype.card A)^(Fintype.card V-Fintype.card M) :=
  (cheap_ball_volume _ _ l b _ le_rfl).trans (weighted_packing C D hA hD s _ hS hR)

theorem weighted_full_radius (C : (M→A) → V→A) (D : M→Finset V) (s : ℕ)
    (hA : 1<Fintype.card A) (hD : ∀ i, Determines C (D i) i)
    (hs : 0<s) (hS : GapAt C s) :
    volume (Fintype.card A) (degrees D) ((s-1)/2) ≤
      (Fintype.card A)^(Fintype.card V-Fintype.card M) :=
  weighted_packing C D hA hD s _ hS (by omega)

theorem binary_length_example (C : (Fin 172→Bool) → Fin 178→Bool) (s : ℕ)
    (hL : LocalityTwo C) (hs : GapAt C s) : s≤4 := by
  exact fixed_alphabet_ceiling C 2 s (by simp) hL hs (by norm_num [Fintype.card_fin, Fintype.card_bool])

theorem same_parameters_large_alphabet {F : Type*} [Field F] [Fintype F]
    (hq : requestCount 178 172<Fintype.card F) :
    ∃ C : (Input 172 6→F) →ₗ[F] (Block 172 6→F),
      LocalityTwo C ∧ MDS C ∧ (∀ s, GapAt C s↔s≤7) := by
  exact exact_tradeoff 172 6 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hq

#print axioms hamming_layers_packing
#print axioms weighted_full_radius
#print axioms binary_length_example
#print axioms same_parameters_large_alphabet
end Unshardable
