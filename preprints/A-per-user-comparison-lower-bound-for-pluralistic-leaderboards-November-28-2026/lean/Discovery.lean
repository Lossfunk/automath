import TreeLaws
import MarkedBallot
import IndependentRows

noncomputable section
open scoped BigOperators Polynomial
namespace Leaderboard
open QueryTree

variable {I : Type*} [DecidableEq I] {n : ℕ}
abbrev RankQuery (I : Type*) (n : ℕ) := I × Fin (n+1) × Fin (n+1)

def touch (l : List (Fin (n+1))) (a : Fin (n+1)) :=
  if a ∈ l then l else l ++ [a]

theorem prefix_touch (l : List (Fin (n+1))) (a : Fin (n+1)) : l <+: touch l a := by
  by_cases h : a ∈ l <;> simp [touch, h, List.prefix_append]

theorem nodup_touch {l : List (Fin (n+1))} (h : l.Nodup) (a : Fin (n+1)) :
    (touch l a).Nodup := by
  by_cases ha : a ∈ l
  · simpa [touch, ha]
  · simpa [touch, ha, List.nodup_append, List.disjoint_singleton] using h

theorem mem_touch (l : List (Fin (n+1))) (a : Fin (n+1)) : a ∈ touch l a := by
  by_cases h : a ∈ l <;> simp [touch, h]

theorem idx_prefix {l k : List (Fin (n+1))} (hp : l <+: k) (a : Fin (n+1))
    (ha : a ∈ l) : k.idxOf a = l.idxOf a := by
  obtain ⟨ys, rfl⟩ := hp
  simp [List.idxOf_append, ha]

def observe (l : I → List (Fin (n+1))) (q : RankQuery I n) (i : I) :=
  if i = q.1 then touch (touch (l i) q.2.1) q.2.2 else l i

theorem observe_prefix (l : I → List (Fin (n+1))) (q : RankQuery I n) (i : I) :
    l i <+: observe l q i := by
  by_cases h : i = q.1
  · simpa [observe, h] using (prefix_touch (l i) q.2.1).trans (prefix_touch _ q.2.2)
  · simp [observe, h]

theorem observe_nodup (l : I → List (Fin (n+1))) (q : RankQuery I n)
    (h : ∀ i, (l i).Nodup) (i : I) : (observe l q i).Nodup := by
  by_cases hi : i = q.1
  · simpa [observe, hi] using nodup_touch (nodup_touch (h i) q.2.1) q.2.2
  · simpa [observe, hi] using h i

theorem observe_left (l : I → List (Fin (n+1))) (q : RankQuery I n) :
    q.2.1 ∈ observe l q q.1 := by
  simpa [observe] using (prefix_touch (touch (l q.1) q.2.1) q.2.2).subset (mem_touch _ _)

theorem observe_right (l : I → List (Fin (n+1))) (q : RankQuery I n) :
    q.2.2 ∈ observe l q q.1 := by simp [observe, mem_touch]

def seen : (I → List (Fin (n+1))) → List (RankQuery I n × Bool) → I → List (Fin (n+1))
  | l, [] => l
  | l, (q,_) :: p => seen (observe l q) p

theorem seen_append (l : I → List (Fin (n+1))) (p s : List (RankQuery I n × Bool)) :
    seen l (p ++ s) = seen (seen l p) s := by
  induction p generalizing l with
  | nil => rfl
  | cons q p ih => exact ih (observe l q.1)

theorem seen_prefix (l : I → List (Fin (n+1))) (p : List (RankQuery I n × Bool)) (i : I) :
    l i <+: seen l p i := by
  induction p generalizing l with
  | nil => simp [seen]
  | cons q p ih => exact (observe_prefix l q.1 i).trans (ih (observe l q.1))

theorem seen_nodup (l : I → List (Fin (n+1))) (p : List (RankQuery I n × Bool))
    (h : ∀ i, (l i).Nodup) (i : I) : (seen l p i).Nodup := by
  induction p generalizing l with
  | nil => exact h i
  | cons q p ih => exact ih (observe l q.1) (observe_nodup l q.1 h)

def slot (l : List (Fin (n+1))) (a : Fin (n+1)) : Fin (n+1) :=
  Fin.ofNat' (n+1) (l.idxOf a)

theorem slot_val {l : List (Fin (n+1))} (h : l.Nodup) {a : Fin (n+1)} (ha : a ∈ l) :
    (slot l a).val = l.idxOf a := by
  have hl : l.length ≤ n+1 := by simpa using h.length_le_card
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr ha) hl)

def discover (a : I → Fin (n+1)) (p : List (RankQuery I n × Bool)) (q : RankQuery I n) :
    RankQuery I n :=
  let l := observe (seen (fun i => [a i]) p) q q.1
  (q.1, slot l q.2.1, slot l q.2.2)

def listEmbed (l : List (Fin (n+1))) (h : l.Nodup) : Fin l.length ↪ Fin (n+1) where
  toFun := l.get
  inj' _ _ he := Fin.ext (h.getElem_inj_iff.mp he)

def listPerm (l : List (Fin (n+1))) (h : l.Nodup) : Equiv.Perm (Fin (n+1)) :=
  alignEmbeddings (listEmbed l h) (Fin.castLEEmb (by simpa using h.length_le_card))

theorem listPerm_at {l : List (Fin (n+1))} (h : l.Nodup) {x : Fin (n+1)} (hx : x ∈ l) :
    listPerm l h x = slot l x := by
  let j : Fin l.length := ⟨l.idxOf x, List.idxOf_lt_length_iff.mpr hx⟩
  have he : listEmbed l h j = x := List.getElem_idxOf _
  change alignEmbeddings (listEmbed l h) _ x = slot l x
  rw [← he, alignEmbeddings_apply]
  apply Fin.ext
  rw [he, slot_val h hx]
  rfl

def remap (σ : I → Equiv.Perm (Fin (n+1))) (q : RankQuery I n) :
    RankQuery I n := (q.1, σ q.1 q.2.1, σ q.1 q.2.2)

def permutationAt (a : I → Fin (n+1)) (p : List (RankQuery I n × Bool)) (i : I) :=
  listPerm (seen (fun i => [a i]) p i) (seen_nodup _ _ (fun _ => by simp) i)

theorem permutationAt_a (a : I → Fin (n+1)) (p : List (RankQuery I n × Bool)) (i : I) :
    permutationAt a p i (a i) = 0 := by
  have hp : [a i] <+: seen (fun i => [a i]) p i := seen_prefix (fun j => [a j]) p i
  have ha := hp.subset (by simp : a i ∈ [a i])
  rw [permutationAt, listPerm_at _ ha]
  apply Fin.ext
  rw [slot_val (seen_nodup _ _ (fun _ => by simp) _) ha, idx_prefix hp _ (by simp)]
  simp

theorem discover_path (a : I → Fin (n+1)) (p s : List (RankQuery I n × Bool)) :
    recodePath (discover a) p s =
      s.map (fun z => (remap (permutationAt a (p ++ s)) z.1, z.2)) := by
  induction s generalizing p with
  | nil => rfl
  | cons z s ih =>
    rcases z with ⟨q,b⟩
    have he : p ++ ((q,b) :: s) = (p ++ [(q,b)]) ++ s := by simp
    have hf : seen (fun i => [a i]) (p ++ ((q,b) :: s)) =
        seen (observe (seen (fun i => [a i]) p) q) s := by rw [seen_append]; rfl
    rw [recodePath, ih, List.map_cons]
    apply congrArg₂ List.cons
    · apply Prod.ext
      · apply Prod.ext
        · rfl
        · apply Prod.ext
          all_goals
            have hp := seen_prefix (observe (seen (fun i => [a i]) p) q) s q.1
            rw [← hf] at hp
          · have hm := observe_left (seen (fun i => [a i]) p) q
            change slot _ _ = permutationAt a _ _ _
            rw [permutationAt, listPerm_at _ (hp.subset hm)]
            unfold slot
            rw [idx_prefix hp _ hm]
          · have hm := observe_right (seen (fun i => [a i]) p) q
            change slot _ _ = permutationAt a _ _ _
            rw [permutationAt, listPerm_at _ (hp.subset hm)]
            unfold slot
            rw [idx_prefix hp _ hm]
      · rfl
    · rw [he]

def answer (v : I → BallotData n) (q : RankQuery I n) :=
  decide (markedScore (v q.1) q.2.1 < markedScore (v q.1) q.2.2)

omit [DecidableEq I] in
theorem answer_relabel (v : I → BallotData n) (σ : I → Equiv.Perm (Fin (n+1)))
    (q : RankQuery I n) :
    answer (fun i => relabelMarked (σ i) (v i)) q = answer v (remap σ q) := by
  simp [answer, remap, relabelMarked_score]

variable [Fintype I]

def panelMass (L : ℝ) (μ : ℝ[X] →ₗ[ℝ] ℝ) (a : I → Fin (n+1)) :=
  productWeight (fun i => markedWeight L μ n (a i))

theorem discovery_preserves_expectation {S : Type*} (L : ℝ) (μ : ℝ[X] →ₗ[ℝ] ℝ)
    (a : I → Fin (n+1)) (t : QueryTree (RankQuery I n) S) (payoff : S → ℝ) :
    (∑ v, panelMass L μ a v * payoff (run (answer v) t)) =
      ∑ v, panelMass L μ (fun _ : I => (0 : Fin (n+1))) v *
        payoff (run (answer v) (recode (discover a) [] t)) := by
  classical
  rw [expectation_paths, expectation_paths, leaves_recode, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  obtain ⟨p,s⟩ := z
  simp only [Function.comp_apply, List.nil_append, discover_path]
  congr 1
  let σ := permutationAt a p
  let e : (I → BallotData n) ≃ (I → BallotData n) :=
    Equiv.piCongrRight fun i => relabelMarked (σ i)
  unfold eventMass
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro v _
  have hw : panelMass L μ a (e v) = panelMass L μ (fun _ : I => (0 : Fin (n+1))) v := by
    simp only [panelMass, productWeight, e, Equiv.piCongrRight_apply, Pi.map_apply, markedWeight_relabel,
      σ, permutationAt_a]
  rw [hw]
  congr 1
  simp only [satisfies, List.mem_map]
  simp only [e, Equiv.piCongrRight_apply, Pi.map_apply, answer_relabel]
  apply propext
  constructor
  · intro hh x hx
    rcases hx with ⟨y,hy, rfl⟩
    exact hh y hy
  · intro hh x hx
    exact hh (remap σ x.1, x.2) ⟨x,hx,rfl⟩

end Leaderboard

#print axioms Leaderboard.discovery_preserves_expectation
