import GadgetData
namespace RankThree

def HProper (f : K → C) : Prop := ∀ a b, (a,b) ∈ hEdges → f a ≠ f b

def adj (a b : K) : Bool := hEdges.contains (a,b) || hEdges.contains (b,a)

lemma adj_ne (f : K → C) (hf : HProper f) (a b : K) (h : adj a b = true) : f a ≠ f b := by
  unfold adj at h
  exact (Bool.or_eq_true_iff.mp h).elim
    (fun h => hf a b (List.contains_iff_mem.mp h))
    (fun h => (hf b a (List.contains_iff_mem.mp h)).symm)

inductive Cert where
  | clash (a b : K)
  | split (a : K) (p q r : Cert)

/-- Preorder decoding. 0..24 are split indices; higher values
encode a clash as 25 + 25*a + b. Fuel bounds depth. -/
def Cert.decode : ℕ → List ℕ → Option (Cert × List ℕ)
  | 0, _ => none
  | _+1, [] => none
  | fuel+1, x :: xs =>
    if x < 25 then do
      let (a,ys) ← decode fuel xs
      let (b,zs) ← decode fuel ys
      let (c,ws) ← decode fuel zs
      return (.split (Fin.ofNat' 25 x) a b c, ws)
    else
      let y := x - 25
      some (.clash (Fin.ofNat' 25 (y/25)) (Fin.ofNat' 25 (y%25)), xs)

def set (p : K → Option C) (a : K) (c : C) : K → Option C :=
  fun v => if v = a then some c else p v

def Cert.check (cert : Cert) (p : K → Option C) : Bool :=
  match cert with
  | .clash a b => adj a b && (match p a,p b with
    | some c,some d => c == d
    | _,_ => false)
  | .split a p₀ p₁ p₂ => p₀.check (set p a 0) && p₁.check (set p a 1) &&
      p₂.check (set p a 2)

lemma C_values (k : C) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> decide

lemma Cert.sound (cert : Cert) (f : K → C) (hf : HProper f)
    (p : K → Option C) (hp : ∀ v c, p v = some c → f v = c)
    (ok : cert.check p = true) : False := by
  induction cert generalizing p with
  | clash a b =>
    have hx := Bool.and_eq_true_iff.mp ok
    have hn := adj_ne f hf a b hx.1
    cases ha : p a <;> cases hb : p b <;> simp [ha,hb] at hx
    exact hn ((hp _ _ ha).trans (hx.2.trans (hp _ _ hb).symm))
  | split a cert₀ cert₁ cert₂ ih₀ ih₁ ih₂ =>
    have h := Bool.and_eq_true_iff.mp ok
    have hh := Bool.and_eq_true_iff.mp h.1
    have lift (c : C) (hc : f a = c) : ∀ v d, set p a c v = some d → f v = d := by
      intro v d hd
      by_cases hv : v = a
      · subst v
        simpa [set,hc] using hd
      · exact hp v d (by simpa [set,hv] using hd)
    rcases C_values (f a) with ha|ha|ha
    · exact ih₀ _ (lift _ ha) hh.1
    · exact ih₁ _ (lift _ ha) hh.2
    · exact ih₂ _ (lift _ ha) h.2

def init : K → Option C := fun x => if x = 0 then some 0 else if x=4 then some 1 else none

def rename (a b c : C) : C := if c=a then 0 else if c=b then 1 else 2

lemma rename_inj : ∀ a b : C, a ≠ b → ∀ x y, rename a b x = rename a b y → x = y := by decide

lemma rename_at_first (a b : C) : rename a b a = 0 := by simp [rename]
lemma rename_at_last (a b : C) (h : a ≠ b) : rename a b b = 1 := by simp [rename,h.symm]

end RankThree
