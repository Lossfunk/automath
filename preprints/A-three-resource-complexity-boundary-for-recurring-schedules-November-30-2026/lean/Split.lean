import Schedule
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace RankThree
open PolyPhase
abbrev V (n : ℕ) := Fin (n+1)
abbrev L (n : ℕ) := Fin (n+2)
abbrev S (n : ℕ) := Fin (n+1)
abbrev T (n : ℕ) := (V n × L n) ⊕ (V n × S n)

def lng {n : ℕ} (a : V n) (i : L n) : T n := Sum.inl (a,i)
def sht {n : ℕ} (a : V n) (i : S n) : T n := Sum.inr (a,i)
def isShort {n : ℕ} (t : T n) : Prop := match t with
  | Sum.inl _ => False
  | Sum.inr _ => True

def owner {n : ℕ} (t : T n) : V n := Sum.elim Prod.fst Prod.fst t

variable {n : ℕ} (A : V n → V n → Prop)

def Cflt (x y : T n) : Prop :=
  match x,y with
  | Sum.inl (a,i),Sum.inl (b,j) => i = b.castSucc ∧ j = a.castSucc ∧ A a b
  | Sum.inl (a,i),Sum.inr (b,j) => a = b ∧ (i = j.castSucc ∨ i = j.succ)
  | Sum.inr (a,i),Sum.inl (b,j) => a = b ∧ (j = i.castSucc ∨ j = i.succ)
  | Sum.inr _,Sum.inr _ => False

lemma Cflt_sym (asym : ∀ a b, A a b → A b a) {x y : T n} (h : Cflt A x y) : Cflt A y x := by
  rcases x with ⟨a,i⟩|⟨a,i⟩ <;> rcases y with ⟨b,j⟩|⟨b,j⟩
  · exact ⟨h.2.1,h.1,asym _ _ h.2.2⟩
  · exact ⟨h.1.symm,h.2⟩
  · exact ⟨h.1.symm,h.2⟩
  · exact h

lemma Cflt_irrefl (ai : ∀ a, ¬ A a a) (x : T n) : ¬ Cflt A x x := by
  cases x with
  | inl p => exact fun h => ai p.1 h.2.2
  | inr p => exact id

lemma links0 (a : V n) (j : S n) : Cflt A (lng a j.castSucc) (sht a j) := ⟨rfl,Or.inl rfl⟩
lemma links1 (a : V n) (j : S n) : Cflt A (lng a j.succ) (sht a j) := ⟨rfl,Or.inr rfl⟩

lemma no_two_shorts (x y : T n) (h : Cflt A x y) (hx : isShort x) (hy : isShort y) : False := by
  cases x <;> cases y <;> first | exact hx | exact hy | exact h

lemma chain_color (f : T n → C)
    (hEq : ∀ x y, Cflt A x y → (isShort x ↔ ¬isShort y) → f x = f y)
    (a : V n) (p : L n) : f (lng a p) = f (lng a 0) := by
  induction p using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have h0 := hEq _ _ (links0 A a j) (by simp [isShort,lng,sht])
    have h1 := hEq _ _ (links1 A a j) (by simp [isShort,lng,sht])
    exact (h1.trans h0.symm).trans ih

lemma coloring_to_schedule (h : Colorable A) : SolvableThree isShort (Cflt A) := by
  obtain ⟨f,hf⟩ := h
  apply schedule_from_signed isShort (Cflt A) (no_two_shorts A)
  refine ⟨fun t => f (owner t), ?_, ?_⟩
  · intro x y hc he
    rcases x with ⟨a,i⟩|⟨a,i⟩ <;> rcases y with ⟨b,j⟩|⟨b,j⟩
    · exact False.elim (he.mpr (by simp [isShort]))
    · exact congrArg f hc.1
    · exact congrArg f hc.1
    · exact False.elim hc
  · intro x y hc hx hy
    rcases x with ⟨a,i⟩|⟨a,i⟩ <;> rcases y with ⟨b,j⟩|⟨b,j⟩
    · exact hf a b hc.2.2
    · exact False.elim (hy trivial)
    · exact False.elim (hx trivial)
    · exact False.elim hc

lemma schedule_to_coloring (h : Solvable isShort (Cflt A)) : Colorable A := by
  obtain ⟨f,hEq,hNe⟩ := schedule_extract isShort (Cflt A) h
  refine ⟨fun a => f (lng a 0), ?_⟩
  intro a b hab
  have h := hNe (lng a b.castSucc) (lng b a.castSucc) ⟨rfl,rfl,hab⟩ id id
  rwa [chain_color A f hEq a,chain_color A f hEq b] at h

lemma schedule_color_iff : Solvable isShort (Cflt A) ↔ Colorable A :=
  ⟨schedule_to_coloring A, fun h => by
    obtain ⟨X,hM,hD,_⟩ := coloring_to_schedule A h
    exact ⟨X,hM,hD⟩⟩

noncomputable section
open Classical

def neighbors (t : T n) : Finset (T n) := Finset.univ.filter (Cflt A t)

lemma degree_bound (t : T n) : (neighbors A t).card ≤ 3 := by
  rcases t with ⟨a,i⟩|⟨a,i⟩
  · let candLL := (Finset.univ.filter (fun b : V n => i = b.castSucc)).image (fun b => lng b a.castSucc)
    let candL := (Finset.univ.filter (fun j : S n => i = j.castSucc)).image (sht a)
    let candR := (Finset.univ.filter (fun j : S n => i = j.succ)).image (sht a)
    have one {α : Type} [Fintype α] {g : α → L n}
        (hg : Function.Injective g) (w : α → T n) :
        ((Finset.univ.filter (fun j => i = g j)).image w).card ≤ 1 := by
      apply Finset.card_image_le.trans
      apply Finset.card_le_one.mpr
      intro j hj k hk
      exact hg ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2)
    have hLL : candLL.card ≤ 1 := one (Fin.castSucc_injective _) _
    have hL : candL.card ≤ 1 := one (Fin.castSucc_injective _) _
    have hR : candR.card ≤ 1 := one (Fin.succ_injective _) _
    have hsub : neighbors A (lng a i) ⊆ candLL ∪ candL ∪ candR := by
      intro z hz
      have hc := (Finset.mem_filter.mp hz).2
      rcases z with ⟨b,j⟩|⟨b,j⟩
      · obtain ⟨h1,h2,h3⟩ := hc
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨b, by simp [h1], by simp [lng,h2]⟩
      · obtain ⟨rfl,h⟩ := hc
        rcases h with h|h
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨j,by simp [h],rfl⟩
        · apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨j,by simp [h],rfl⟩
    have hq := Finset.card_le_card hsub
    have h1 := Finset.card_union_le candLL candL
    have h2 := Finset.card_union_le (candLL ∪ candL) candR
    exact show (neighbors A (lng a i)).card ≤ 3 by omega
  · have hsub : neighbors A (sht a i) ⊆ {lng a i.castSucc,lng a i.succ} := by
      intro z hz
      have hc := (Finset.mem_filter.mp hz).2
      rcases z with ⟨b,j⟩|⟨b,j⟩
      · obtain ⟨rfl,rfl|rfl⟩ := hc <;> simp [lng]
      · exact False.elim hc
    have hh := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    simp only [Finset.card_singleton] at hh
    exact hh.trans (by decide)

def certLabel (tag : V n → Finset (Fin 10)) (t : T n) : Finset (Fin 10) :=
  if isShort t then (tag (owner t))ᶜ else tag (owner t)

lemma cert_size (tag : V n → Finset (Fin 10)) (hcard : ∀ a, (tag a).card = 4) (t : T n) :
    (certLabel tag t).card = if isShort t then 6 else 4 := by
  rcases t with ⟨a,p⟩|⟨a,p⟩
  · simpa [certLabel,isShort,owner] using hcard a
  · simp [certLabel,isShort,owner,Finset.card_compl,hcard]

lemma cert_compatible (tag : V n → Finset (Fin 10))
    (hdisj : ∀ a b, A a b → Disjoint (tag a) (tag b))
    {x y : T n} (h : Cflt A x y) : Disjoint (certLabel tag x) (certLabel tag y) := by
  rcases x with ⟨a,i⟩|⟨a,i⟩ <;> rcases y with ⟨b,j⟩|⟨b,j⟩
  · simpa [certLabel,isShort,owner] using hdisj a b h.2.2
  · obtain ⟨rfl,_⟩ := h
    simp [certLabel,isShort,owner, Finset.disjoint_left]
  · obtain ⟨rfl,_⟩ := h
    simp [certLabel,isShort,owner, Finset.disjoint_left]
  · exact False.elim h

#print axioms schedule_color_iff
#print axioms degree_bound
#print axioms cert_compatible
end
end RankThree
