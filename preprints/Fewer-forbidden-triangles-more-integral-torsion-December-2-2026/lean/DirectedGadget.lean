import BlockSaturation
import Mathlib.Data.Fintype.Card

namespace DirectedGadget
variable {X : Type*} [DecidableEq X]
abbrev Arc (X : Type*) := {e : X × X // e.1 ≠ e.2}

def src (e : Arc X) : X := e.1.1
def dst (e : Arc X) : X := e.1.2

def touch (e : Arc X) (r : Bool × X) : Bool :=
  decide ((if r.1 then dst e else src e) = r.2)

def bundle (r : Bool × X) : X := r.2
def cap (_ : Bool × X) : Nat := 1
def legal (t : Finset (Arc X)) : Prop := Saturation.feasible touch cap t

theorem has_vertex (e : Arc X) (v : X) :
    BlockSaturation.hasVertex touch bundle e v ↔ src e=v ∨ dst e=v := by
  constructor
  · rintro ⟨⟨b,x⟩,hx,ht⟩
    change x=v at hx
    subst x
    cases b <;> simp [touch] at ht
    · exact .inl ht
    · exact .inr ht
  · rintro (h|h)
    · exact ⟨(false,v),rfl,by simp [touch,h]⟩
    · exact ⟨(true,v),rfl,by simp [touch,h]⟩

theorem legal_iff (t : Finset (Arc X)) :
    legal t ↔ ∀ e ∈ t, ∀ f ∈ t, src e=src f ∨ dst e=dst f → e=f := by
  constructor
  · intro h e he f hf hh
    rcases hh with hs | ht
    · have hh := Finset.card_le_one.mp (h (false,src f))
      exact hh e (Finset.mem_filter.mpr ⟨he,by simp [touch,hs]⟩) f
        (Finset.mem_filter.mpr ⟨hf,by simp [touch]⟩)
    · have hh := Finset.card_le_one.mp (h (true,dst f))
      exact hh e (Finset.mem_filter.mpr ⟨he,by simp [touch,ht]⟩) f
        (Finset.mem_filter.mpr ⟨hf,by simp [touch]⟩)
  · intro h r
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨hen,t1⟩ := Finset.mem_filter.mp he
    obtain ⟨hfn,t2⟩ := Finset.mem_filter.mp hf
    rcases r with ⟨b,x⟩
    cases b <;> simp [touch] at t1 t2
    · exact h e hen f hfn (.inl (t1.trans t2.symm))
    · exact h e hen f hfn (.inr (t1.trans t2.symm))

structure Triangle (X : Type*) where
  a : X
  b : X
  c : X
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a

def e0 (u : Triangle X) : Arc X := ⟨(u.a,u.b),u.ab⟩
def e1 (u : Triangle X) : Arc X := ⟨(u.b,u.c),u.bc⟩
def e2 (u : Triangle X) : Arc X := ⟨(u.c,u.a),u.ca⟩

def edges (u : Triangle X) : Finset (Arc X) := {e0 u,e1 u,e2 u}
def pts (u : Triangle X) : Finset X := {u.a,u.b,u.c}

theorem size_vertices (u : Triangle X) : (pts u).card=3 := by
  simp [pts,Finset.card_insert_of_not_mem,
    u.ab,u.bc,Ne.symm u.ca]

theorem tri_legal (u : Triangle X) : legal (edges u) := by
  apply (legal_iff _).mpr
  intro e he f hf h
  simp only [edges,Finset.mem_insert,Finset.mem_singleton] at he hf
  rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;>
    simp [e0,e1,e2,src,dst,u.ab,u.bc,u.ca,Ne.symm u.ab,Ne.symm u.bc,Ne.symm u.ca] at *

theorem hit_of_edge (u : Triangle X) {e : Arc X} (he : e ∈ edges u) {x : X}
    (hv : BlockSaturation.hasVertex touch bundle e x) : x ∈ pts u := by
  simp only [has_vertex] at hv
  simp only [edges,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl <;> rcases hv with h|h <;> rw [← h] <;>
    simp [pts,e0,e1,e2,src,dst]

theorem vertex_hit (u : Triangle X) {x : X} (hx : x ∈ pts u) (b : Bool) :
    ∃ e ∈ edges u, touch e (b,x) = true := by
  simp only [pts,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> cases b
  · exact ⟨e0 u,by simp [edges],by simp [e0,touch,src]⟩
  · exact ⟨e2 u,by simp [edges],by simp [e2,touch,dst]⟩
  · exact ⟨e1 u,by simp [edges],by simp [e1,touch,src]⟩
  · exact ⟨e0 u,by simp [edges],by simp [e0,touch,dst]⟩
  · exact ⟨e2 u,by simp [edges],by simp [e2,touch,src]⟩
  · exact ⟨e1 u,by simp [edges],by simp [e1,touch,dst]⟩

theorem tri_full (u : Triangle X) : BlockSaturation.full touch bundle cap (edges u) := by
  rintro ⟨b,x⟩ ⟨e,he,hx⟩
  have hpos : 0 < Saturation.load touch (edges u) (b,x) := by
    obtain ⟨e,he,eh⟩ := vertex_hit u (hit_of_edge u he hx) b
    exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,eh⟩⟩
  have h := tri_legal u (b,x)
  change Saturation.load touch (edges u) (b,x) ≤ 1 at h
  change Saturation.load touch (edges u) (b,x) = 1
  omega

theorem tri_connected (u : Triangle X) :
    BlockSaturation.connected touch bundle (edges u) := by
  intro e he f hf
  simp only [edges,Finset.mem_insert,Finset.mem_singleton] at he hf
  rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl
  · exact .refl
  · exact Relation.ReflTransGen.single ⟨by simp [edges],by simp [edges],u.b,
      (has_vertex ..).mpr (.inr rfl),(has_vertex ..).mpr (.inl rfl)⟩
  · exact Relation.ReflTransGen.single ⟨by simp [edges],by simp [edges],u.a,
      (has_vertex ..).mpr (.inl rfl),(has_vertex ..).mpr (.inr rfl)⟩
  · exact Relation.ReflTransGen.single ⟨by simp [edges],by simp [edges],u.b,
      (has_vertex ..).mpr (.inl rfl),(has_vertex ..).mpr (.inr rfl)⟩
  · exact .refl
  · exact Relation.ReflTransGen.single ⟨by simp [edges],by simp [edges],u.c,
      (has_vertex ..).mpr (.inr rfl),(has_vertex ..).mpr (.inl rfl)⟩
  · exact Relation.ReflTransGen.single ⟨by simp [edges],by simp [edges],u.a,
      (has_vertex ..).mpr (.inr rfl),(has_vertex ..).mpr (.inl rfl)⟩
  · exact Relation.ReflTransGen.single ⟨by simp [edges],by simp [edges],u.c,
      (has_vertex ..).mpr (.inl rfl),(has_vertex ..).mpr (.inr rfl)⟩
  · exact .refl

theorem residual_outside {u : Triangle X} {t : Finset (Arc X)}
    (hu : edges u ⊆ t) (ht : legal t) {f : Arc X} (hf : f ∈ t \ edges u) :
    src f ∉ pts u ∧ dst f ∉ pts u := by
  have ho : ∀ x ∈ pts u, ¬ BlockSaturation.hasVertex touch bundle f x := by
    intro x hx
    obtain ⟨e,he,et⟩ := vertex_hit u hx false
    exact BlockSaturation.new_edges_avoid touch bundle cap hu ht (tri_full u) he hf
      ⟨(false,x),rfl,et⟩
  exact ⟨fun h => ho _ h ((has_vertex ..).mpr (.inl rfl)),
    fun h => ho _ h ((has_vertex ..).mpr (.inr rfl))⟩

theorem triangles_disjoint {u v : Triangle X} {t : Finset (Arc X)}
    (hu : edges u ⊆ t) (hv : edges v ⊆ t) (ht : legal t) (h : edges u ≠ edges v) :
    Disjoint (pts u) (pts v) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨e,he,es⟩ := vertex_hit u hx false
  obtain ⟨f,hf,fs⟩ := vertex_hit v hy false
  exact BlockSaturation.disjoint_vertices touch bundle cap hu hv ht
    (tri_full u) (tri_full v) (tri_connected u) (tri_connected v) h e he f hf x
    ⟨(false,x),rfl,es⟩ ⟨(false,x),rfl,fs⟩

theorem one_triangle_at_most_one_leftover {u v : Triangle X} [Fintype X]
    (hX : Fintype.card X=7) {t : Finset (Arc X)}
    (hu : edges u ⊆ t) (hv : edges v ⊆ t) (ht : legal t) (h : edges u ≠ edges v) :
    t = edges u ∪ edges v := by
  apply Finset.Subset.antisymm _ (Finset.union_subset hu hv)
  intro e he
  by_contra hn
  have hh : src e ∉ pts u ∪ pts v ∧ dst e ∉ pts u ∪ pts v := by
    have ha := residual_outside hu ht (Finset.mem_sdiff.mpr ⟨he,fun g =>
      hn (Finset.mem_union_left _ g)⟩)
    have hb := residual_outside hv ht (Finset.mem_sdiff.mpr ⟨he,fun g =>
      hn (Finset.mem_union_right _ g)⟩)
    exact ⟨fun h => (Finset.mem_union.mp h).elim ha.1 hb.1,
      fun h => (Finset.mem_union.mp h).elim ha.2 hb.2⟩
  have hx : (pts u ∪ pts v).card=6 := by
    rw [Finset.card_union_of_disjoint (triangles_disjoint hu hv ht h),
      size_vertices,size_vertices]
  let Q : Finset X := insert (src e) (insert (dst e) (pts u ∪ pts v))
  have n1 : src e ∉ insert (dst e) (pts u∪pts v) := by
    simp only [Finset.mem_insert,not_or]
    exact ⟨e.2,hh.1⟩
  have hQ : Q.card=8 := by
    unfold Q
    rw [Finset.card_insert_of_not_mem n1,Finset.card_insert_of_not_mem hh.2,hx]
  have hc := Finset.card_le_univ Q
  omega

end DirectedGadget
#print axioms DirectedGadget.residual_outside
#print axioms DirectedGadget.triangles_disjoint
#print axioms DirectedGadget.one_triangle_at_most_one_leftover
