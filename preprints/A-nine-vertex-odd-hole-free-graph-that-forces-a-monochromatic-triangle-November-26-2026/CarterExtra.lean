import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace CarterExtra

/-- The two ten-vertex graphs. The bit chooses cyclic distance 1 or 3
between the missed antihole vertices. Vertices 7 and 8 are nonadjacent;
vertex 7 misses 0, and vertex 8 misses the chosen vertex. Vertex 9 is universal. -/
def adjacent (far : Bool) (a b : Fin 10) : Bool :=
  let m : Nat := if far then 3 else 1
  let p := min a.val b.val
  let q := max a.val b.val
  a != b && !((q < 7 && ((p + 1) % 7 == q || (q + 1) % 7 == p)) ||
    (p == 7 && q == 8) || (p == 0 && q == 7) || (p == m && q == 8))

variable (far : Bool)

def Adj (a b : Fin 10) : Prop := adjacent far a b = true
instance (a b : Fin 10) : Decidable (Adj far a b) := inferInstanceAs (Decidable (_ = true))

theorem adj_symm : ∀ a b : Fin 10, Adj far a b ↔ Adj far b a := by cases far <;> decide
theorem adj_irrefl : ∀ a : Fin 10, ¬ Adj far a a := by cases far <;> decide

def Triangle (a b c : Fin 10) : Prop := Adj far a b ∧ Adj far a c ∧ Adj far b c
instance (a b c : Fin 10) : Decidable (Triangle far a b c) :=
  inferInstanceAs (Decidable (Adj far a b ∧ Adj far a c ∧ Adj far b c))

def Clique (s : Finset (Fin 10)) : Prop :=
  ∀ a b : Fin 10, a ∈ s → b ∈ s → a ≠ b → Adj far a b
instance (s : Finset (Fin 10)) : Decidable (Clique far s) :=
  inferInstanceAs (Decidable (∀ a b : Fin 10, a ∈ s → b ∈ s → a ≠ b → Adj far a b))

private def cliqueList (l : List (Fin 10)) : Bool :=
  l.all fun a => l.all fun b => (a == b) || adjacent far a b

theorem no_clique_six : ∀ s : Finset (Fin 10), s.card = 6 → ¬ Clique far s := by
  have check : ((List.finRange 10).sublists.all fun l =>
      (l.length != 6) || !cliqueList far l) = true := by cases far <;> decide
  intro s hs hclique
  let l := (List.finRange 10).filter (fun a => decide (a ∈ s))
  have hlsub : l.Sublist (List.finRange 10) := List.filter_sublist
  have hl' : ∀ a : Fin 10, a ∈ l ↔ a ∈ s := by
    intro a
    simp [l, List.mem_finRange]
  have hl : l.toFinset = s := by ext a; exact List.mem_toFinset.trans (hl' a)
  have hlen : l.length = 6 := by rw [← List.toFinset_card_of_nodup (hlsub.nodup (List.nodup_finRange 10)),hl,hs]
  have hp : cliqueList far l = true := by
    unfold cliqueList
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    by_cases heq : a = b
    · simp [heq]
    · have h : adjacent far a b = true := hclique a b ((hl' a).1 ha) ((hl' b).1 hb) heq
      simp [h]
  have hcontra := List.all_eq_true.mp check l (List.mem_sublists.mpr hlsub)
  simp [hlen,hp] at hcontra

/-- The adjacency is induced: every nonconsecutive pair is a nonedge. -/
def CycleAdj {n : ℕ} (i j : Fin n) : Prop :=
  (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val

instance {n : ℕ} (i j : Fin n) : Decidable (CycleAdj i j) :=
  inferInstanceAs (Decidable (_ = _ ∨ _ = _))

def HasInducedCycle (n : ℕ) : Prop :=
  ∃ f : Fin n → Fin 10, Function.Injective f ∧
    ∀ i j, Adj far (f i) (f j) ↔ CycleAdj i j

private def isFive (a b c d e : Fin 10) : Bool :=
  adjacent far a b && adjacent far b c && !adjacent far a c &&
    adjacent far c d && !adjacent far a d && !adjacent far b d &&
    adjacent far d e && adjacent far a e && !adjacent far b e && !adjacent far c e

private theorem no_five_configuration :
    ∀ a b c d e : Fin 10,
      ¬ (Adj far a b ∧ Adj far b c ∧ ¬ Adj far a c ∧ Adj far c d ∧ ¬ Adj far a d ∧ ¬ Adj far b d ∧
      Adj far d e ∧ Adj far a e ∧ ¬ Adj far b e ∧ ¬ Adj far c e) := by
  have check : ((List.finRange 10).all fun a =>
    (List.finRange 10).all fun b => (List.finRange 10).all fun c =>
    (List.finRange 10).all fun d => (List.finRange 10).all fun e =>
      !isFive far a b c d e) = true := by cases far <;> decide
  intro a b c d e ⟨hab,hbc,hnac,hcd,hnad,hnbd,hde,hae,hnbe,hnce⟩
  have ha := List.all_eq_true.mp check a (List.mem_finRange a)
  have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
  have hc := List.all_eq_true.mp hb c (List.mem_finRange c)
  have hd := List.all_eq_true.mp hc d (List.mem_finRange d)
  have he := List.all_eq_true.mp hd e (List.mem_finRange e)
  simp only [Adj,Bool.not_eq_true] at *
  simp [isFive,hab,hbc,hnac,hcd,hnad,hnbd,hde,hae,hnbe,hnce] at he

theorem no_five_hole : ¬ HasInducedCycle far 5 := by
  rintro ⟨f, _, h⟩
  exact no_five_configuration far (f 0) (f 1) (f 2) (f 3) (f 4)
    ⟨(h 0 1).2 (by decide), (h 1 2).2 (by decide), (fun p => (by decide : ¬ CycleAdj (0 : Fin 5) 2) ((h 0 2).1 p)),
    (h 2 3).2 (by decide), (fun p => (by decide : ¬ CycleAdj (0 : Fin 5) 3) ((h 0 3).1 p)),
    (fun p => (by decide : ¬ CycleAdj (1 : Fin 5) 3) ((h 1 3).1 p)),
    (h 3 4).2 (by decide), (h 0 4).2 (by decide),
    (fun p => (by decide : ¬ CycleAdj (1 : Fin 5) 4) ((h 1 4).1 p)),
    (fun p => (by decide : ¬ CycleAdj (2 : Fin 5) 4) ((h 2 4).1 p))⟩

private theorem no_independent_triple :
    ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
      ¬ Adj far a b → ¬ Adj far a c → ¬ Adj far b c → False := by cases far <;> decide

theorem no_long_hole (n : ℕ) (hn : 6 ≤ n) : ¬ HasInducedCycle far n := by
  rintro ⟨f, hi, h⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  let c : Fin n := ⟨4, by omega⟩
  have hab : a ≠ b := by intro e; have he := congrArg Fin.val e; simp [a,b,c] at he
  have hac : a ≠ c := by intro e; have he := congrArg Fin.val e; simp [a,b,c] at he
  have hbc : b ≠ c := by intro e; have he := congrArg Fin.val e; simp [a,b,c] at he
  apply no_independent_triple far (f a) (f b) (f c) (hi.ne hab) (hi.ne hac) (hi.ne hbc)
  · intro had
    have hh := (h a b).1 had
    simp [CycleAdj, a, b, Nat.mod_eq_of_lt (show 1 < n by omega),
      Nat.mod_eq_of_lt (show 3 < n by omega)] at hh
  · intro had
    have hh := (h a c).1 had
    simp [CycleAdj, a, c, Nat.mod_eq_of_lt (show 1 < n by omega),
      Nat.mod_eq_of_lt (show 5 < n by omega)] at hh
  · intro had
    have hh := (h b c).1 had
    simp [CycleAdj, b, c, Nat.mod_eq_of_lt (show 3 < n by omega),
      Nat.mod_eq_of_lt (show 5 < n by omega)] at hh

theorem no_odd_hole (n : ℕ) (hn : 5 ≤ n) (_ : n % 2 = 1) : ¬ HasInducedCycle far n := by
  by_cases he : n = 5
  · subst n
    exact no_five_hole far
  · exact no_long_hole far n (by omega)

private def binary : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 => [false,true].flatMap fun b => (binary n).map (Fin.cons b)

private theorem mem_binary {n : ℕ} (f : Fin n → Bool) : f ∈ binary n := by
  induction n with
  | zero =>
      simp only [binary,List.mem_singleton]
      funext a
      exact Fin.elim0 a
  | succ n ih =>
      simp only [binary,List.mem_flatMap,List.mem_map]
      refine ⟨f 0, ?_, fun i => f i.succ, ih _, ?_⟩
      · cases f 0 <;> decide
      · funext i
        refine Fin.cases ?_ (fun k => ?_) i
        · rfl
        · rfl

private def triList : List (Fin 9 × Fin 9 × Fin 9) :=
  (List.finRange 9).flatMap fun a => (List.finRange 9).flatMap fun b =>
    ((List.finRange 9).filter fun c => a < b && b < c &&
      adjacent far a.castSucc b.castSucc && adjacent far a.castSucc c.castSucc &&
      adjacent far b.castSucc c.castSucc).map fun c => (a,b,c)

private theorem triList_valid (a b c : Fin 9)
    (h : (a,b,c) ∈ triList far) :
    Triangle far a.castSucc b.castSucc c.castSucc := by
  simp only [triList,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq] at h
  obtain ⟨a',_,b',_,c',hc,rfl,rfl,rfl⟩ := h
  simp [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨_,_⟩,hab⟩,hac⟩,hbc⟩ := hc
  exact ⟨hab,hac,hbc⟩

private theorem inner_vertex_arrow :
    ∀ d : Fin 9 → Bool, ∃ u v w : Fin 9,
      Triangle far u.castSucc v.castSucc w.castSucc ∧ d u = d v ∧ d u = d w := by
  have check : ((binary 9).all fun d => (triList far).any fun (u,v,w) =>
    (d u == d v) && (d u == d w)) = true := by cases far <;> decide
  intro d
  obtain ⟨⟨u,v,w⟩,hp,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp check d (mem_binary d))
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  exact ⟨u,v,w,triList_valid far u v w hp,he.1,he.2⟩

private theorem apex_adjacent : ∀ v : Fin 9, Adj far 9 v.castSucc := by cases far <;> decide

def MonochromaticTriangle (color : Fin 10 → Fin 10 → Bool) (a b c : Fin 10) : Prop :=
  Triangle far a b c ∧ color a b = color a c ∧ color a b = color b c

/-- Colors are extended arbitrarily to nonedges. Symmetry on edges, as for
an honest coloring of unordered edges, is enough. -/
theorem edge_arrow (color : Fin 10 → Fin 10 → Bool)
    (_ : ∀ a b, Adj far a b → color a b = color b a) :
    ∃ a b c, MonochromaticTriangle far color a b c := by
  let d : Fin 9 → Bool := fun v => color 9 v.castSucc
  obtain ⟨u, v, w, ht, huv, huw⟩ := inner_vertex_arrow far d
  let a := u.castSucc
  let b := v.castSucc
  let c := w.castSucc
  change color 9 a = color 9 b at huv
  change color 9 a = color 9 c at huw
  change Triangle far a b c at ht
  by_cases hab : color a b = color 9 a
  · exact ⟨9, a, b, ⟨apex_adjacent far u, apex_adjacent far v, ht.1⟩, huv, hab.symm⟩
  by_cases hac : color a c = color 9 a
  · exact ⟨9, a, c, ⟨apex_adjacent far u, apex_adjacent far w, ht.2.1⟩, huw, hac.symm⟩
  by_cases hbc : color b c = color 9 a
  · exact ⟨9, b, c, ⟨apex_adjacent far v, apex_adjacent far w, ht.2.2⟩, huv.symm.trans huw, huv.symm.trans hbc.symm⟩
  refine ⟨a,b,c,ht,?_,?_⟩
  · cases h : color 9 a <;> simp [h] at hab hac <;> rw [hab, hac]
  · cases h : color 9 a <;> simp [h] at hab hbc <;> rw [hab, hbc]

def rows1 : List (List (Fin 5)) :=
  [[0, 3, 3, 4, 4, 1, 1, 2, 2, 0],
  [3, 0, 1, 1, 4, 4, 3, 2, 2, 0],
  [4, 2, 0, 1, 1, 3, 3, 4, 2, 0],
  [3, 1, 1, 0, 2, 2, 3, 4, 4, 0],
  [4, 4, 1, 1, 0, 2, 2, 3, 3, 0],
  [2, 3, 3, 1, 1, 0, 2, 4, 4, 0],
  [2, 4, 3, 3, 1, 1, 0, 2, 4, 0],
  [2, 1, 3, 3, 4, 4, 2, 0, 1, 0],
  [1, 2, 2, 3, 3, 4, 4, 1, 0, 0],
  [2, 4, 0, 0, 1, 1, 2, 3, 3, 0]]

def rows3 : List (List (Fin 5)) :=
  [[0, 1, 1, 4, 4, 2, 2, 3, 3, 0],
  [2, 0, 1, 1, 3, 3, 2, 4, 4, 0],
  [1, 1, 0, 2, 2, 3, 3, 4, 4, 0],
  [4, 1, 1, 0, 2, 2, 4, 3, 3, 0],
  [4, 2, 2, 3, 0, 1, 1, 4, 3, 0],
  [2, 3, 3, 1, 1, 0, 2, 4, 4, 0],
  [2, 2, 3, 3, 1, 1, 0, 4, 4, 0],
  [2, 3, 3, 1, 4, 4, 2, 0, 1, 0],
  [1, 2, 2, 3, 3, 4, 4, 1, 0, 0],
  [2, 0, 0, 4, 1, 1, 2, 3, 3, 0]]

def deletionColor (d a : Fin 10) : Fin 5 :=
  (((if far then rows3 else rows1).getD d.val []).getD a.val 0)

theorem deletion_five_coloring : ∀ d a b : Fin 10,
    a ≠ d → b ≠ d → Adj far a b → deletionColor far d a ≠ deletionColor far d b :=
  by cases far <;> decide

def c5 (a b : Fin 5) : Bool :=
  (a.val + 1) % 5 == b.val || (b.val + 1) % 5 == a.val

theorem c5_good : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
    ¬ (c5 a b = c5 a c ∧ c5 a b = c5 b c) := by decide

/-- The edge coloring inherited from the complementary pair of C₅s on K₅. -/
def deletionEdgeColor (d a b : Fin 10) : Bool :=
  c5 (deletionColor far d a) (deletionColor far d b)

theorem deletion_edge_good (d a b c : Fin 10)
    (ha : a ≠ d) (hb : b ≠ d) (hc : c ≠ d) :
    ¬ MonochromaticTriangle far (deletionEdgeColor far d) a b c := by
  intro h
  obtain ⟨⟨hab, hac, hbc⟩, h₁, h₂⟩ := h
  exact c5_good _ _ _ (deletion_five_coloring far d a b ha hb hab)
    (deletion_five_coloring far d a c ha hc hac)
    (deletion_five_coloring far d b c hb hc hbc) ⟨h₁,h₂⟩

theorem deletion_edge_symmetric : ∀ d a b : Fin 10,
    deletionEdgeColor far d a b = deletionEdgeColor far d b a := by
  intro d a b
  simp only [deletionEdgeColor, c5]
  rw [Bool.or_comm]

/-- Each of the two graphs answers Carter's K₆ question and is minimal
under proper induced subgraphs: every vertex deletion has a good edge coloring. -/
theorem induced_minimal_witness :
    (∀ a : Fin 10, ¬ Adj far a a) ∧ (∀ a b, Adj far a b ↔ Adj far b a) ∧
    (∀ s : Finset (Fin 10), s.card = 6 → ¬ Clique far s) ∧
    (∀ n : ℕ, 5 ≤ n → n % 2 = 1 → ¬ HasInducedCycle far n) ∧
    (∀ color : Fin 10 → Fin 10 → Bool, (∀ a b, Adj far a b → color a b = color b a) →
      ∃ a b c, MonochromaticTriangle far color a b c) ∧
    (∀ d, ∃ color : Fin 10 → Fin 10 → Bool,
      (∀ a b, color a b = color b a) ∧
      (∀ a b c, a ≠ d → b ≠ d → c ≠ d → ¬ MonochromaticTriangle far color a b c)) :=
  ⟨adj_irrefl far, adj_symm far, no_clique_six far, no_odd_hole far, edge_arrow far,
    fun d => ⟨deletionEdgeColor far d, deletion_edge_symmetric far d, deletion_edge_good far d⟩⟩

def TwoDisjointEdgesInduced (a b c d : Fin 10) : Prop :=
  Adj far a b ∧ Adj far c d ∧ ¬ Adj far a c ∧ ¬ Adj far a d ∧
    ¬ Adj far b c ∧ ¬ Adj far b d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

instance (a b c d : Fin 10) : Decidable (TwoDisjointEdgesInduced far a b c d) :=
  inferInstanceAs (Decidable (Adj far a b ∧ Adj far c d ∧ ¬ Adj far a c ∧ ¬ Adj far a d ∧
    ¬ Adj far b c ∧ ¬ Adj far b d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d))

theorem distinguish_near : ∃ a b c d : Fin 10, TwoDisjointEdgesInduced false a b c d := by decide
theorem distinguish_far : ¬ ∃ a b c d : Fin 10, TwoDisjointEdgesInduced true a b c d := by decide

/-- No adjacency-preserving and adjacency-reflecting relabeling exists. -/
theorem nonisomorphic :
    ¬ ∃ f : Fin 10 ≃ Fin 10, ∀ a b, Adj false a b ↔ Adj true (f a) (f b) := by
  rintro ⟨f,h⟩
  obtain ⟨a,b,c,d,hab,hcd,hac,had,hbc,hbd,hne₁,hne₂,hne₃,hne₄⟩ := distinguish_near
  exact distinguish_far ⟨f a, f b, f c, f d, (h a b).1 hab, (h c d).1 hcd,
    fun p => hac ((h a c).2 p), fun p => had ((h a d).2 p),
    fun p => hbc ((h b c).2 p), fun p => hbd ((h b d).2 p),
    f.injective.ne hne₁, f.injective.ne hne₂, f.injective.ne hne₃, f.injective.ne hne₄⟩

#print axioms induced_minimal_witness
#print axioms nonisomorphic

end CarterExtra
