import Masks
import DataTrees
namespace StanleyGraph
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def point (i : Nat) : Band := allVerts[i]?.getD (middle 0)
def replay (goal : Nat) : List (Nat×Nat) → Nat → Option Nat
  | [],m => some m
  | (i,j)::es,m =>
      if (m.testBit (point i).val.val && goal.testBit (point j).val.val &&
              decide (adj (point i) (point j))) then
        replay goal es (m ||| bit (point j))
      else none
def tether (goal : Nat) (root : Band) (m : Nat) : Prop :=
  ∀ x∈decode m, Relation.ReflTransGen (localAdj (decode goal)) root x
theorem replay_sound {goal : Nat} {r : Band} {m t : Nat} {es : List (Nat×Nat)}
    (h : replay goal es m=some t)
    (hs : decode m⊆decode goal) (ht : tether goal r m) : tether goal r t := by
  induction es generalizing m with
  | nil =>
    simp [replay] at h
    simpa [h] using ht
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    simp only [replay] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      have hi : point i∈decode m := hc.1.1
      have hj : point j∈decode goal := hc.1.2
      have ha : adj (point i) (point j) := of_decide_eq_true hc.2
      apply ih h
      · intro x hx
        rcases mem_or.mp hx with hx|hx
        · exact hs hx
        · simpa [(mem_bit _ _).mp hx] using hj
      · intro x hx
        rcases mem_or.mp hx with hx|hx
        · exact ht x hx
        · rw [(mem_bit _ _).mp hx]
          exact (ht _ hi).tail ⟨hs hi,hj,ha⟩
    · contradiction
def checkTree (goal : Nat) (data : Nat×List (Nat×Nat)) : Bool :=
  let r := point data.1
  goal.testBit r.val.val && (replay goal data.2 (bit r)==some goal)
theorem checkTree_sound {g : Nat} {data : Nat×List (Nat×Nat)}
    (h : checkTree g data=true) : connected (decode g) := by
  simp only [checkTree,Bool.and_eq_true,beq_iff_eq] at h
  let r := point data.1
  have hr : r∈decode g := h.1
  have ht : tether g r g := replay_sound h.2
    (fun x hx => ((mem_bit _ _).mp hx).symm ▸ hr)
    (fun x hx => ((mem_bit _ _).mp hx).symm ▸ Relation.ReflTransGen.refl)
  refine ⟨⟨r,hr⟩,?_⟩
  intro x hx y hy
  have hs : Symmetric (localAdj (decode g)) := fun {_ _} h => ⟨h.2.1,h.1,adjSymm h.2.2⟩
  exact (Relation.ReflTransGen.symmetric hs (ht _ hx)).trans (ht _ hy)
def treeAt (i : Nat) : Nat×List (Nat×Nat) := trees[i]?.getD (0,[])
def whole : Nat := 917435
theorem all_decode : decode whole=Set.univ := by
  have h : ∀ x : Band, whole.testBit x.val.val=true := by decide
  ext x
  exact ⟨fun _ => trivial,fun _ => h x⟩
theorem band_connected : connected Set.univ := by
  rw [← all_decode]
  exact checkTree_sound (show checkTree whole (treeAt diffSize)=true by rfl)
end StanleyGraph
