import MatchingComponent
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finite.Sum
import Mathlib.Logic.Equiv.Fin.Basic

namespace EditGraphProduct
open MatchingComponent

variable {U V W X : Type*}

def Contains (H : Graph U) (G : Graph V) : Prop :=
  ∃ f : U → V, Function.Injective f ∧ ∀ u v, H.adj u v ↔ G.adj (f u) (f v)

abbrev Space (H : Graph U) (V : Type*) := {G : Graph V // ¬ Contains H G}

def Move {H : Graph U} (G K : Space H V) : Prop := G.val.Edit K.val

def related {H : Graph U} (G K : Space H V) : Prop := Relation.EqvGen Move G K

def componentsSetoid (H : Graph U) (V : Type*) : Setoid (Space H V) where
  r := related
  iseqv := ⟨.refl,fun h => .symm _ _ h,fun h₁ h₂ => .trans _ _ _ h₁ h₂⟩

abbrev Components (H : Graph U) (V : Type*) := Quotient (componentsSetoid H V)

theorem map_related {H : Graph U} {f : Space H V → Space H W}
    (hf : ∀ G K, Move G K → Move (f G) (f K)) {G K : Space H V}
    (h : related G K) : related (f G) (f K) := by
  induction h with
  | rel x y h => exact .rel _ _ (hf x y h)
  | refl x => exact .refl (f x)
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

private def restrictGraph (G : Graph W) (e : V → W) : Graph V :=
  ⟨fun a b=>G.adj (e a) (e b),G.symm,fun a=>G.loopless (e a)⟩

private theorem restrict_avoids {H : Graph U} {G : Graph W}
    (e : V → W) (hi : Function.Injective e) (h : ¬Contains H G) :
    ¬ Contains H (restrictGraph G e) := by
  rintro ⟨f,hf,he⟩
  exact h ⟨e∘ f,hi.comp hf,he⟩

private theorem restrict_edit (G K : Graph W) (e : V → W) (hi : Function.Injective e)
    (h : G.Edit K) : (restrictGraph G e).Edit (restrictGraph K e) := by
  classical
  rcases h with rfl | ⟨p,q,hn,he⟩
  · exact .inl rfl
  by_cases has : ∃ a b, Graph.Pair p q (e a) (e b)
  · obtain ⟨a,b,hab⟩ := has
    have hne : a ≠ b := by
      intro hh
      rcases hab with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact hn (h₁.symm.trans ((congrArg e hh).trans h₂))
      · exact hn (h₂.symm.trans ((congrArg e hh).symm.trans h₁))
    refine .inr ⟨a,b,hne,fun x y hp => he (e x) (e y) ?_⟩
    intro hxy
    apply hp
    rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact .inl ⟨hi (hx.trans ha.symm),hi (hy.trans hb.symm)⟩
    · exact .inr ⟨hi (hx.trans hb.symm),hi (hy.trans ha.symm)⟩
    · exact .inr ⟨hi (hx.trans hb.symm),hi (hy.trans ha.symm)⟩
    · exact .inl ⟨hi (hx.trans ha.symm),hi (hy.trans hb.symm)⟩
  · refine .inl (Graph.eq_of_adj_iff (fun x y => he _ _ (fun h => has ⟨x,y,h⟩)))

def restrictState {H : Graph U} (e : V → W) (hi : Function.Injective e)
    (G : Space H W) : Space H V := ⟨restrictGraph G.val e,restrict_avoids e hi G.property⟩

theorem restrict_move {H : Graph U} (e : V → W) (hi : Function.Injective e)
    (G K : Space H W) (h : Move G K) : Move (restrictState e hi G) (restrictState e hi K) :=
  restrict_edit G.val K.val e hi h

def restrictComponent {H : Graph U} (e : V → W) (hi : Function.Injective e) :
    Components H W → Components H V :=
  Quotient.lift (fun a => Quotient.mk _ (restrictState e hi a))
    (fun _ _ h => Quotient.sound (map_related (restrict_move e hi) h))

/-- A nontrivial bipartition of H with all cross adjacencies equal to p. -/
def HasUniformCut (H : Graph U) (p : Prop) : Prop :=
  ∃ c : U → Bool, (∃ u, c u = false) ∧ (∃ v, c v = true) ∧
    ∀ u v, c u ≠ c v → (H.adj u v ↔ p)

/-- A graph and its complement cannot both admit an edgeless cut. -/
theorem one_cut_absent (H : Graph U) :
    (¬ HasUniformCut H False) ∨ (¬ HasUniformCut H True) := by
  classical
  by_cases h : HasUniformCut H False
  · right
    intro H'
    obtain ⟨c,⟨a,ha⟩,⟨b,hb⟩,hn⟩ := h
    obtain ⟨d,⟨x,hx⟩,⟨y,hy⟩,he⟩ := H'
    have hcab : c a ≠ c b := by rw [ha,hb]; decide
    have hdab : d a = d b := by
      by_contra hne
      exact (hn a b hcab).mp ((he a b hne).mpr trivial)
    have ex : ∃ z, d a ≠ d z := by
      cases h : d a
      · exact ⟨y,by rw [hy]; decide⟩
      · exact ⟨x,by rw [hx]; decide⟩
    obtain ⟨z,hz⟩ := ex
    by_cases hh : c a ≠ c z
    · exact (hn a z hh).mp ((he a z hz).mpr trivial)
    · have h' : c a = c z := Classical.not_not.mp hh
      have hbc : c b ≠ c z := fun hd => hcab (h'.trans hd.symm)
      exact (hn b z hbc).mp ((he b z (fun h => hz (hdab.trans h))).mpr trivial)
  · exact Or.inl h

def glue (p : Prop) (G : Graph V) (K : Graph W) : Graph (V ⊕ W) where
  adj
    | .inl a, .inl b => G.adj a b
    | .inr a, .inr b => K.adj a b
    | _, _ => p
  symm := by intro a b; cases a <;> cases b <;> first | exact G.symm | exact K.symm | exact id
  loopless := by intro a; cases a <;> first | apply G.loopless | apply K.loopless

private def side : V ⊕ W → Bool
  | .inl _ => false
  | .inr _ => true

theorem glue_preserves_avoidance {H : Graph U} {p : Prop} (hp : ¬ HasUniformCut H p)
    {G : Graph V} {K : Graph W} (hg : ¬ Contains H G) (hk : ¬ Contains H K) :
    ¬ Contains H (glue p G K) := by
  classical
  rintro ⟨f,hi,hf⟩
  by_cases hLeft : ∃ u v, f u = Sum.inl v
  · by_cases hRight : ∃ u w, f u = Sum.inr w
    · apply hp
      obtain ⟨a,v,ha⟩ := hLeft
      obtain ⟨b,w,hb⟩ := hRight
      refine ⟨fun x => side (f x), ⟨a,by simp [ha,side]⟩, ⟨b,by simp [hb,side]⟩, ?_⟩
      intro x y hxy
      have h := hf x y
      cases hx : f x <;> cases hy : f y <;> simp [hx,hy,side] at hxy h ⊢ <;>
        exact h
    · have all (x : U) : ∃ v, f x = Sum.inl v := by
        cases he : f x with
        | inl v => exact ⟨v,rfl⟩
        | inr w => exact False.elim (hRight ⟨x,w,he⟩)
      let g := fun x => Classical.choose (all x)
      have hg' (x : U) : f x = .inl (g x) := Classical.choose_spec (all x)
      refine hg ⟨g,fun x y he => hi ((hg' x).trans ((congrArg Sum.inl he).trans (hg' y).symm)),?_⟩
      intro x y
      simpa only [hg' x,hg' y] using hf x y
  · have all (x : U) : ∃ w, f x = Sum.inr w := by
      cases he : f x with
      | inl v => exact False.elim (hLeft ⟨x,v,he⟩)
      | inr w => exact ⟨w,rfl⟩
    let k := fun x => Classical.choose (all x)
    have hk' (x : U) : f x = .inr (k x) := Classical.choose_spec (all x)
    refine hk ⟨k,fun x y he => hi ((hk' x).trans ((congrArg Sum.inr he).trans (hk' y).symm)),?_⟩
    intro x y
    simpa only [hk' x,hk' y] using hf x y

def glueState {H : Graph U} {p : Prop} (hp : ¬ HasUniformCut H p)
    (G : Space H V) (K : Space H W) : Space H (V ⊕ W) :=
  ⟨glue p G.val K.val,glue_preserves_avoidance hp G.property K.property⟩

private theorem glue_move_left {H : Graph U} {p : Prop} (hp : ¬ HasUniformCut H p)
    (K : Space H W) (G G' : Space H V) (h : Move G G') :
    Move (glueState hp G K) (glueState hp G' K) := by
  rcases h with h | ⟨x,y,hxy,he⟩
  · have h' : G = G' := Subtype.ext h
    subst G'
    exact .inl rfl
  · refine .inr ⟨.inl x,.inl y,fun e => hxy (Sum.inl.inj e),?_⟩
    rintro (a|a) (b|b) hab
    · exact he a b (fun h => hab (h.elim (fun q => .inl ⟨congrArg Sum.inl q.1,congrArg Sum.inl q.2⟩)
        (fun q => .inr ⟨congrArg Sum.inl q.1,congrArg Sum.inl q.2⟩)))
    · rfl
    · rfl
    · rfl

private theorem glue_move_right {H : Graph U} {p : Prop} (hp : ¬ HasUniformCut H p)
    (G : Space H V) (K K' : Space H W) (h : Move K K') :
    Move (glueState hp G K) (glueState hp G K') := by
  rcases h with h | ⟨x,y,hxy,he⟩
  · have h' : K = K' := Subtype.ext h
    subst K'
    exact .inl rfl
  · refine .inr ⟨.inr x,.inr y,fun e => hxy (Sum.inr.inj e),?_⟩
    rintro (a|a) (b|b) hab
    · rfl
    · rfl
    · rfl
    · exact he a b (fun h => hab (h.elim (fun q => .inl ⟨congrArg Sum.inr q.1,congrArg Sum.inr q.2⟩)
        (fun q => .inr ⟨congrArg Sum.inr q.1,congrArg Sum.inr q.2⟩)))

def componentProduct {H : Graph U} {p : Prop} (hp : ¬ HasUniformCut H p) :
    Components H V × Components H W → Components H (V ⊕ W) :=
  fun (a,b) => Quotient.liftOn₂ a b (fun G K => Quotient.mk _ (glueState hp G K))
    (fun _G K G' _K' hG hK => Quotient.sound
      (.trans _ _ _ (map_related (glue_move_left hp K) hG) (map_related (glue_move_right hp G') hK)))

theorem componentProduct_injective {H : Graph U} {p : Prop} (hp : ¬ HasUniformCut H p) :
    Function.Injective (componentProduct (V:=V) (W:=W) hp) := by
  let rL : Components H (V ⊕ W) → Components H V := restrictComponent Sum.inl Sum.inl_injective
  let rR : Components H (V ⊕ W) → Components H W := restrictComponent Sum.inr Sum.inr_injective
  apply Function.LeftInverse.injective (g := fun a => (rL a,rR a))
  rintro ⟨a,b⟩
  induction a,b using Quotient.inductionOn₂ with
  | _ G K => rfl

/-- The Cartesian product of the two component sets injects into
components on their disjoint label union, for any single forbidden H. -/
theorem embeds_component_product (H : Graph U) (V : Type*) (W : Type*) :
    Nonempty (Components H V × Components H W ↪ Components H (V ⊕ W)) := by
  rcases one_cut_absent H with h | h
  · exact ⟨⟨componentProduct h,componentProduct_injective h⟩⟩
  · exact ⟨⟨componentProduct h,componentProduct_injective h⟩⟩

instance finiteGraph [Finite V] : Finite (Graph V) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  let code (G : Graph V) (a b : V) : Bool := decide (G.adj a b)
  exact Finite.of_injective code (fun G K h => Graph.eq_of_adj_iff (fun a b => by
    have he : code G a b = code K a b := congrFun (congrFun h a) b
    simpa only [code,decide_eq_decide] using he))

instance finiteComponents (H : Graph U) [Finite V] : Finite (Components H V) :=
  Finite.of_surjective (Quotient.mk (componentsSetoid H V)) (fun q =>
    Quotient.inductionOn q (fun a => ⟨a,rfl⟩))

noncomputable def componentCount (H : Graph U) (V : Type*) [Finite V] : ℕ :=
  @Fintype.card _ (Fintype.ofFinite (Components H V))

theorem component_count_sum (H : Graph U) (V W : Type*) [Finite V] [Finite W] :
    componentCount H V * componentCount H W ≤ componentCount H (V ⊕ W) := by
  letI : Fintype (Components H V) := Fintype.ofFinite _
  letI : Fintype (Components H W) := Fintype.ofFinite _
  letI : Fintype (Components H (V ⊕ W)) := Fintype.ofFinite _
  obtain ⟨f⟩ := embeds_component_product H V W
  simpa only [componentCount,Fintype.card_prod] using
    Fintype.card_le_of_injective f f.injective

/-- Relabeling a host along an equivalence preserves its components. -/
def relabelComponents {H : Graph U} (e : V ≃ W) : Components H V ≃ Components H W where
  toFun := restrictComponent e.symm e.symm.injective
  invFun := restrictComponent e e.injective
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ G =>
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      apply Graph.eq_of_adj_iff
      intro a b
      change G.val.adj (e.symm (e a)) (e.symm (e b)) ↔ G.val.adj a b
      rw [e.symm_apply_apply,e.symm_apply_apply]
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ G =>
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      apply Graph.eq_of_adj_iff
      intro a b
      change G.val.adj (e (e.symm a)) (e (e.symm b)) ↔ G.val.adj a b
      rw [e.apply_symm_apply,e.apply_symm_apply]

/-- Supermultiplicativity of the number of labeled H-free edit components. -/
theorem component_count_supermultiplicative (H : Graph U) (m n : ℕ) :
    componentCount H (Fin m) * componentCount H (Fin n) ≤ componentCount H (Fin (m+n)) := by
  have h := component_count_sum H (Fin m) (Fin n)
  have hc : componentCount H (Fin m ⊕ Fin n) = componentCount H (Fin (m+n)) := by
    letI : Fintype (Components H (Fin m ⊕ Fin n)) := Fintype.ofFinite _
    letI : Fintype (Components H (Fin (m+n))) := Fintype.ofFinite _
    unfold componentCount
    exact Fintype.card_congr (relabelComponents finSumFinEquiv)
  exact hc ▸ h

/-- Product lower bound for repeated equal blocks and one remainder block. -/
theorem component_count_blocks (H : Graph U) (m k r : ℕ) :
    componentCount H (Fin m) ^ k * componentCount H (Fin r) ≤
      componentCount H (Fin (k*m+r)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc
      _ = componentCount H (Fin m) *
          (componentCount H (Fin m) ^ k * componentCount H (Fin r)) := by ac_rfl
      _ ≤ componentCount H (Fin m) * componentCount H (Fin (k*m+r)) :=
        Nat.mul_le_mul_left _ ih
      _ ≤ componentCount H (Fin (m+(k*m+r))) :=
        component_count_supermultiplicative H m (k*m+r)
      _ = componentCount H (Fin ((k+1)*m+r)) := by
        rw [Nat.add_mul, Nat.one_mul]
        congr 2
        omega

/-- A forbidden graph with two distinct vertices admits a state at every order. -/
theorem component_count_pos (H : Graph U) (h : ∃ a b : U, a ≠ b) (n : ℕ) :
    0 < componentCount H (Fin n) := by
  classical
  obtain ⟨a,b,hab⟩ := h
  have state : Nonempty (Space H (Fin n)) := by
    by_cases he : H.adj a b
    · exact ⟨⟨Graph.empty _, fun ⟨f,hf,hpres⟩ => (hpres a b).mp he⟩⟩
    · exact ⟨⟨Graph.complete _, fun ⟨f,hf,hpres⟩ => he ((hpres a b).mpr
          (fun hf' => hab (hf hf')))⟩⟩
  letI : Nonempty (Space H (Fin n)) := state
  letI : Nonempty (Components H (Fin n)) := state.elim (fun G => ⟨Quotient.mk _ G⟩)
  letI : Fintype (Components H (Fin n)) := Fintype.ofFinite _
  exact Fintype.card_pos

/-- Disconnection at one order propagates to every larger order. -/
theorem component_disconnection_monotone (H : Graph U) (h : ∃ a b : U, a ≠ b)
    {m n : ℕ} (hmn : m ≤ n) (hm : 2 ≤ componentCount H (Fin m)) :
    2 ≤ componentCount H (Fin n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact le_trans (by simpa using Nat.mul_le_mul hm (component_count_pos H h r))
    (component_count_supermultiplicative H m r)

/-- The question of eventual disconnection is equivalent to finding one disconnected order. -/
theorem eventual_disconnection_iff (H : Graph U) (h : ∃ a b : U, a ≠ b) :
    (∃ m, ∀ n ≥ m, 2 ≤ componentCount H (Fin n)) ↔
    (∃ n, 2 ≤ componentCount H (Fin n)) := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, hm m le_rfl⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, fun _ hmn => component_disconnection_monotone H h hmn hm⟩

#print axioms component_count_blocks
#print axioms eventual_disconnection_iff
#print axioms component_count_supermultiplicative
#print axioms embeds_component_product
end EditGraphProduct

namespace EditGraphProduct
open MatchingComponent

/-- One disconnected order gives an exponential lower bound at all orders. -/
theorem component_count_exponential {U : Type*} (H : Graph U)
    (h : ∃ a b : U, a ≠ b) (m n : ℕ) (hm : 2 ≤ componentCount H (Fin m)) :
    2 ^ (n / m) ≤ componentCount H (Fin n) := by
  have hblocks := component_count_blocks H m (n / m) (n % m)
  rw [Nat.mul_comm (n / m) m, Nat.div_add_mod] at hblocks
  calc
    _ ≤ componentCount H (Fin m) ^ (n / m) := Nat.pow_le_pow_left hm _
    _ ≤ componentCount H (Fin m) ^ (n / m) * componentCount H (Fin (n % m)) := by
      simpa using Nat.mul_le_mul_left (componentCount H (Fin m) ^ (n / m))
        (component_count_pos H h (n % m))
    _ ≤ _ := hblocks

#print axioms component_count_exponential
end EditGraphProduct
