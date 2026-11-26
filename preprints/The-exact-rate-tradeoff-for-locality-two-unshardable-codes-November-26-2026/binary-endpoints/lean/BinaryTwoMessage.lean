import BinaryJump

open Finset
namespace Unshardable
variable {M V : Type*} [Fintype M] [Fintype V] [DecidableEq M] [DecidableEq V]

theorem binary_two_message_gap_le_one (C : (M→Bool) → V→Bool)
    (hk : Fintype.card M=2) (hL : LocalityTwo C) (s : ℕ) (hG : GapAt C s) : s≤1 := by
  classical
  by_cases H : s≤1
  · exact H
  exfalso
  let hne : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  let i : M := Classical.choice hne
  obtain ⟨D,hD,hDet⟩ := hL i
  have hi : i∈determined C D := (mem_determined C D i).mpr hDet
  have hDpos : 0<(determined C D).card := Finset.card_pos.mpr ⟨i,hi⟩
  have hAll : (determined C D).card=Fintype.card M := by
    rcases lt_or_eq_of_le (Finset.card_le_univ (determined C D)) with hl|he
    · have h := hG D hl
      omega
    · exact he
  have hd : Fintype.card D=Fintype.card M := by
    rw [Fintype.card_coe]
    have h := determined_card_le C D (by simp [Fintype.card_bool])
    omega
  let e : M ≃ D := Fintype.equivOfCardEq hd.symm
  let f : M ↪ V := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let P : (M→Bool) → M→Bool := fun x j => C x (f j)
  have d_mem (v : V) (hv : v∈D) : ∃ u : M, f u=v :=
    ⟨e.symm ⟨v,hv⟩, by change (e (e.symm ⟨v,hv⟩)).val=v; simp⟩
  have hP : LocalityTwo P := by
    intro j
    refine ⟨univ,by simp [hk],?_⟩
    intro x y he
    have hA := (Finset.card_eq_iff_eq_univ _).mp hAll
    have hd := (mem_determined C D j).mp (hA.symm ▸ Finset.mem_univ j)
    apply hd x y
    intro v hv
    obtain ⟨u,hu⟩ := d_mem v hv
    simpa [P,hu] using he u (Finset.mem_univ u)
  have hPP : GapAt P s := by
    intro S hS
    have he : determined P S=determined C (S.map f) := by
      ext j
      rw [mem_determined,mem_determined]
      constructor
      · intro H x y he
        apply H x y
        intro i hi
        exact he (f i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
      · intro H x y he
        apply H x y
        intro v hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
        exact he i hi
    rw [he] at hS ⊢
    exact hG _ hS
  have e := unit_binary_gap_le_one P hP (by omega) s hPP
  omega

theorem binary_extra_gap_exact (k : ℕ) (hk : 3≤k) (s : ℕ) :
    GapAt (star (k:=k)) s ↔ s≤2 := by
  constructor
  · intro hg
    have hc : Fintype.card (Store k) - Fintype.card (Fin k)=1 := by simp
    apply locality_two_converse (star (k:=k)) (by simp [ZMod.card])
      (by simpa using (show 1≤k by omega)) (star_local k) hg 1 (by omega)
    · rw [hc]
    · rw [hc]
      simp [balancedTop,Nat.mod_one,_root_.min_zero]
      omega
  · intro h S hS
    exact h.trans (binary_star_gap k hk S hS)

#print axioms binary_two_message_gap_le_one
#print axioms binary_extra_gap_exact
end Unshardable
