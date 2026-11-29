import GadgetData

namespace RankThree

def Proper {V : Type*} (A : V → V → Prop) (f : V → C) : Prop :=
  ∀ a b, A a b → f a ≠ f b

def Colorable {V : Type*} (A : V → V → Prop) : Prop := ∃ f, Proper A f

abbrev Vertex (n m : ℕ) := Fin n ⊕ (Fin m × K)

variable {n m : ℕ} (u v : Fin m → Fin n)

def embed (e : Fin m) (j : K) : Vertex n m :=
  if j = 0 then Sum.inl (u e) else Sum.inr (e,j)

def port (e : Fin m) : Vertex n m := Sum.inr (e,4)

def Arc (a b : Vertex n m) : Prop :=
  (∃ e i j, (i,j) ∈ gEdges ∧ a = embed u e i ∧ b = embed u e j) ∨
    (∃ e, a = port (n := n) e ∧ b = Sum.inl (v e))

def Link (a b : Vertex n m) : Prop := Arc u v a b ∨ Arc u v b a

def tagged (x : Vertex n m) : Finset (Fin 10) :=
  match x with | Sum.inl _ => lab 0 | Sum.inr (_,j) => lab j

lemma tag_embed (e : Fin m) (i : K) : tagged (embed u e i) = lab i := by
  by_cases hi : i = 0 <;> simp [embed,tagged,hi]

lemma tag_disjoint (a b : Vertex n m) (hab : Link u v a b) :
    Disjoint (tagged a) (tagged b) := by
  have one (x y : Vertex n m) (hh : Arc u v x y) : Disjoint (tagged x) (tagged y) := by
    rcases hh with ⟨e,i,j,he,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · simpa only [tag_embed] using lab_g i j he
    · exact lab_anchor
  exact hab.elim (one a b) (fun h => (one b a h).symm)

lemma tag_card (a : Vertex n m) : (tagged a).card = 4 := by
  cases a with
  | inl i => exact lab_card 0
  | inr x => exact lab_card x.2

lemma color_equiv (eq_gadget : ∀ f : K → C, (∀ a b, (a,b) ∈ gEdges → f a ≠ f b) → f 0 = f 4) : Colorable (Link u v) ↔
    ∃ f : Fin n → C, ∀ e, f (u e) ≠ f (v e) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun j => f (Sum.inl j), fun e => ?_⟩
    have he := eq_gadget (f ∘ embed u e)
      (fun a b h => hf _ _ (Or.inl (Or.inl ⟨e,a,b,h,rfl,rfl⟩)))
    have he' : f (Sum.inl (u e)) = f (port (n := n) e) := by
      simpa [Function.comp_def,embed,port] using he
    change f (Sum.inl (u e)) ≠ f (Sum.inl (v e))
    rw [he']
    exact hf _ _ (Or.inl (Or.inr ⟨e,rfl,rfl⟩))
  · rintro ⟨f,hf⟩
    let F : Vertex n m → C := Sum.elim f (fun (e,j) => extend (f (u e)) j)
    have eq (e : Fin m) (j : K) : F (embed u e j) = extend (f (u e)) j := by
      by_cases h : j = 0 <;> simp [F,embed,h,extend_first]
    have one (a b : Vertex n m) (hab : Arc u v a b) : F a ≠ F b := by
      rcases hab with ⟨e,i,j,he,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · rw [eq,eq]
        exact extend_proper (f (u e)) i j he
      · simpa [port,F,extend_last] using hf e
    exact ⟨F, fun a b h => h.elim (one a b) (fun h => (one b a h).symm)⟩

#print axioms color_equiv
end RankThree
