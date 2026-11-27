import Core
import DataBand
namespace StanleyGraph
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def decode (mask : Nat) : Set Band := {x | mask.testBit x.val.val = true}
def bit (x : Band) : Nat := 2^x.val.val
theorem raw_inj {x y : Band} (h : x.val.val=y.val.val) : x=y := by
  cases x; cases y; congr; exact Fin.ext h
@[simp] theorem mem_bit (x y : Band) : y∈decode (bit x) ↔ y=x := by
  change (2^x.val.val).testBit y.val.val=true ↔ y=x
  rw [Nat.testBit_two_pow,decide_eq_true_eq]
  exact ⟨fun h => (raw_inj h).symm,fun h => h ▸ rfl⟩
@[simp] theorem mem_or {a b : Nat} {x : Band} : x∈decode (a ||| b) ↔ x∈decode a ∨ x∈decode b := by
  change (a ||| b).testBit x.val.val=true ↔ _
  rw [Nat.testBit_or,Bool.or_eq_true_iff]
  rfl
theorem decode_xor (a b : Nat) : decode (a ^^^ b) = difference (decode a) (decode b) := by
  ext x
  change (a ^^^ b).testBit x.val.val=true ↔ _
  rw [Nat.testBit_xor]
  change (a.testBit x.val.val ^^ b.testBit x.val.val)=true ↔
    (a.testBit x.val.val=true ∧ ¬b.testBit x.val.val=true) ∨
    (b.testBit x.val.val=true ∧ ¬a.testBit x.val.val=true)
  cases a.testBit x.val.val <;> cases b.testBit x.val.val <;> decide
def canAdd (x : Band) (m : Nat) : Bool :=
  allVerts.all (fun y => !(m.testBit y.val.val && decide (adj x y)))
theorem canAdd_iff {x : Band} {m : Nat} :
    canAdd x m=true ↔ ∀ y∈decode m, ¬adj x y := by
  simp only [canAdd,List.all_eq_true]
  constructor
  · intro h y hy he
    have hh := h y (completeVerts y)
    change m.testBit y.val.val=true at hy
    simp [hy,he] at hh
  · intro h y _
    by_cases hy : m.testBit y.val.val=true
    · have hh := h y hy
      simp [hy,hh]
    · simp [Bool.eq_false_of_not_eq_true hy]
def enums : List Band → List Nat
  | [] => [0]
  | v::vs => let tail := enums vs
             tail ++ ((tail.filter (canAdd v)).map (fun m => m ||| bit v))
theorem enum_complete (L : List Band) (A : Set Band) (hA : anti A)
    (hL : ∀ x∈A, x∈L) : ∃ m∈enums L, decode m=A := by
  classical
  induction L generalizing A with
  | nil =>
    refine ⟨0,by simp [enums],?_⟩
    ext x
    have hn : x∉A := fun h => by simpa using hL x h
    simp [decode,hn]
  | cons v vs ih =>
    by_cases hv : v∈A
    · obtain ⟨m,hm,he⟩ := ih (A\{v})
        (fun {_ _} hx hy => hA hx.1 hy.1)
        (fun x hx => (List.mem_cons.mp (hL x hx.1)).resolve_left (fun h => hx.2 h))
      refine ⟨m ||| bit v,List.mem_append_right _ (List.mem_map.mpr ⟨m,?_,rfl⟩),?_⟩
      · apply List.mem_filter.mpr
        refine ⟨hm,canAdd_iff.mpr ?_⟩
        rw [he]
        exact fun y hy => hA hv hy.1
      · ext x
        rw [mem_or,mem_bit,he]
        constructor
        · rintro (⟨h,_⟩|rfl)
          · exact h
          · exact hv
        · intro hx
          by_cases h : x=v
          · exact Or.inr h
          · exact Or.inl ⟨hx,h⟩
    · obtain ⟨m,hm,he⟩ := ih A hA (fun x hx =>
        (List.mem_cons.mp (hL x hx)).resolve_left (fun h => hv (h ▸ hx)))
      exact ⟨m,List.mem_append_left _ hm,he⟩
theorem enum_sound (L : List Band) {m : Nat} (h : m∈enums L) : anti (decode m) := by
  induction L generalizing m with
  | nil =>
    have he : m=0 := by simpa [enums] using h
    subst m
    intro x y hx
    change (0:Nat).testBit x.val.val=true at hx
    simp at hx
  | cons v vs ih =>
    simp only [enums,List.mem_append,List.mem_map,List.mem_filter] at h
    rcases h with h|⟨u,⟨hu,ha⟩,rfl⟩
    · exact ih h
    · intro x y hx hy
      have hx' : x∈decode u ∨ x=v := by simpa only [mem_or,mem_bit] using hx
      have hy' : y∈decode u ∨ y=v := by simpa only [mem_or,mem_bit] using hy
      rcases hx' with hx'|hx'
      · rcases hy' with hy'|hy'
        · exact ih hu hx' hy'
        · subst y
          exact fun e => canAdd_iff.mp ha x hx' (adjSymm e)
      · subst x
        rcases hy' with hy'|hy'
        · exact canAdd_iff.mp ha y hy'
        · subst y
          exact adjIrrefl v
theorem data_enum : (List.range limit).map am = enums allVerts := by rfl
def shape (i : Nat) : Set Band := decode (am i)
theorem shape_antichain {i : Nat} (hi : i<limit) : anti (shape i) := by
  apply enum_sound allVerts
  rw [← data_enum]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
theorem shape_complete (A : Set Band) (hA : anti A) :
    ∃ i<limit, shape i=A := by
  obtain ⟨m,hm,he⟩ := enum_complete allVerts A hA (fun x _ => completeVerts x)
  rw [← data_enum] at hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  exact ⟨i,List.mem_range.mp hi,he⟩
end StanleyGraph
