import BandConnect
namespace StanleyGraph
set_option maxRecDepth 20000
set_option maxHeartbeats 0
structure Row where
  root : Nat
  dist : Array Nat
  parent : Array Nat
  edge : Array Nat
  radius : Array Nat
def getD (r : Row) (i : Nat) : Nat := pick r.dist 3 i
def getP (r : Row) (i : Nat) : Nat := pick r.parent 10 i
def getE (r : Row) (i : Nat) : Nat := pick r.edge 10 i
def getB (r : Row) (b : Nat) : Nat := r.radius[b]?.getD 0
def pathOk (r : Row) (i : Nat) : Bool :=
  let d := getD r i
  let p := getP r i
  let e := getE r i
  if d=0 then i==r.root
  else decide (d≤5 ∧ p<limit ∧ getD r p+1=d ∧ e<diffSize ∧ (am i ^^^ am p)=dm e)
def pathSound (r : Row) : Prop :=
  ∀ i<limit, Walk chainEdge (getD r i) (shape i) (shape r.root)
theorem pathOk_sound (r : Row) (checked : ∀ i<limit, pathOk r i=true)
    (conn : ∀ e<diffSize, connected (decode (dm e))) : pathSound r := by
  have hh (d : Nat) : ∀ i<limit, getD r i=d → Walk chainEdge d (shape i) (shape r.root) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hi hd
      have hc := checked i hi
      simp only [pathOk] at hc
      split at hc
      · next hzero =>
        have he : i=r.root := beq_iff_eq.mp hc
        have hz : d=0 := hd.symm.trans hzero
        rw [hz,he]
        exact Walk.nil _
      · next _ =>
        have hc := of_decide_eq_true hc
        have hp : getD r (getP r i)+1=d := hc.2.2.1.trans hd
        have ht := ih _ (by omega) _ hc.2.1 rfl
        have hs : difference (shape i) (shape (getP r i))=decode (dm (getE r i)) := by
          rw [shape,shape,← decode_xor,hc.2.2.2.2]
        have he : chainEdge (shape i) (shape (getP r i)) :=
          ⟨shape_antichain hi,shape_antichain hc.2.1,hs ▸ conn _ hc.2.2.2.1⟩
        exact hp ▸ Walk.step he ht
  exact fun i hi => hh _ i hi rfl
def gather (f : Nat→Nat) : List Nat → Nat
  | [] => 0
  | x::xs => f x ||| gather f xs
theorem gather_bit (f : Nat→Nat) (L : List Nat) (j : Nat) :
    (gather f L).testBit j=true ↔ ∃ i∈L, (f i).testBit j=true := by
  induction L with
  | nil => simp [gather]
  | cons x xs ih =>
    simp only [gather,Nat.testBit_or,Bool.or_eq_true_iff,ih,List.mem_cons]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨x,Or.inl rfl,h⟩
      · exact ⟨i,Or.inr hi,h⟩
    · rintro ⟨i,he,hi⟩
      rcases he with rfl|h
      · exact Or.inl hi
      · exact Or.inr ⟨i,h,hi⟩
def ball (r : Row) (budget : Nat) : Nat :=
  gather (fun i => if getD r i≤budget then 2^i else 0) (List.range limit)
theorem ball_bit {r : Row} {b j : Nat} :
    (ball r b).testBit j=true ↔ j<limit ∧ getD r j≤b := by
  unfold ball
  rw [gather_bit]
  constructor
  · rintro ⟨i,hi,he⟩
    have h : getD r i≤b := by by_contra hn; simp [hn] at he
    have e : i=j := by simpa [h,Nat.testBit_two_pow] using he
    subst i
    exact ⟨List.mem_range.mp hi,h⟩
  · intro ⟨hj,h⟩
    exact ⟨j,List.mem_range.mpr hj,by simp [h,Nat.testBit_two_pow]⟩
def full : Nat := 2^limit - 1
theorem full_bit {i : Nat} (hi : i<limit) : full.testBit i=true := by
  unfold full
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi
def cover (row : Nat→Row) (i : Nat) : Nat :=
  gather (fun k => if getD (row k) i≤5 then getB (row k) (5-getD (row k) i) else 0) (List.range 17)
theorem exact_cover_sound (row : Nat→Row)
    (pc : ∀ k<17, ∀ i<limit, pathOk (row k) i=true)
    (tc : ∀ k<diffSize, checkTree (dm k) (treeAt k)=true)
    (bc : ∀ k<17, ∀ b≤5, getB (row k) b=ball (row k) b)
    (cv : ∀ i<limit, cover row i=full)
    {S T : Set Band} (hS : anti S) (hT : anti T) :
    ∃ n≤5, Walk chainEdge n S T := by
  obtain ⟨i,hi,hs⟩ := shape_complete S hS
  obtain ⟨j,hj,ht⟩ := shape_complete T hT
  have hcov : (cover row i).testBit j=true := (cv i hi).symm ▸ full_bit hj
  unfold cover at hcov
  obtain ⟨k,hk,hbit⟩ := (gather_bit _ _ _).mp hcov
  have hk' := List.mem_range.mp hk
  let r := row k
  change (if getD r i≤5 then getB r (5-getD r i) else 0).testBit j=true at hbit
  by_cases hdi : getD r i≤5
  · rw [if_pos hdi,bc k hk' _ (Nat.sub_le _ _)] at hbit
    have hdj : getD r j≤5-getD r i := (ball_bit.mp hbit).2
    have p := pathOk_sound r (pc k hk') (fun _ h => checkTree_sound (tc _ h))
    exact ⟨_, by omega,hs ▸ ht ▸ Walk.append (p i hi) (Walk.reverse (p j hj))⟩
  · simp [hdi] at hbit
theorem chunk_sound {p : Nat→Bool} {lo count : Nat}
    (h : (List.range' lo count).all p=true)
    {i : Nat} (hl : lo≤i) (hh : i<lo+count) : p i=true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hl,hh⟩)
#print axioms exact_cover_sound
end StanleyGraph
