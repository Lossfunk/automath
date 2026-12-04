import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Escape

variable {V : Type*}

def cost (w : V → Nat) (l : List V) : Nat := (l.map w).sum

theorem cost_append (w : V → Nat) (a b : List V) :
    cost w (a ++ b) = cost w a + cost w b := by
  simp [cost, List.sum_append]

theorem first_bad (b : V → Bool) (xs : List V)
    (h : ∃ x ∈ xs, b x = false) :
    ∃ p x tail, xs = p ++ x :: tail ∧ (∀ z ∈ p, b z = true) ∧ b x = false := by
  induction xs with
  | nil => simp at h
  | cons q qs ih =>
    by_cases hb : b q = true
    · have ex : ∃ x ∈ qs, b x = false := by
        obtain ⟨x,hx,hx'⟩ := h
        rcases List.mem_cons.mp hx with rfl | hm
        · simp [hb] at hx'
        · exact ⟨x,hm,hx'⟩
      obtain ⟨p,x,t,he,hp,hx⟩ := ih ex
      refine ⟨q::p,x,t,by rw [he]; rfl,?_,hx⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hb
      · exact hp z hz
    · exact ⟨[],q,qs,rfl, by simp, by simpa using hb⟩

def chain (R : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: tail => R a b ∧ chain R (b :: tail)

theorem chain_tail (R : V → V → Prop) (a : V) (t : List V)
    (h : chain R (a :: t)) : chain R t := by
  cases t with
  | nil => trivial
  | cons b ts => exact h.2

theorem chain_drop_prefix (R : V → V → Prop) (p t : List V)
    (h : chain R (p ++ t)) : chain R t := by
  induction p with
  | nil => exact h
  | cons a tail ih => exact ih (chain_tail R a (tail ++ t) h)

theorem chain_to_last (R : V → V → Prop) (m s : List V) (u v : V)
    (h : chain R (u :: m ++ v :: s)) : chain R (u :: m ++ [v]) := by
  induction m generalizing u with
  | nil => exact ⟨h.1,trivial⟩
  | cons z zs ih => exact ⟨h.1,ih z h.2⟩

theorem chain_prefix (R : V → V → Prop) (p s : List V)
    (h : chain R (p ++ s)) : chain R p := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    cases p with
    | nil => trivial
    | cons b tail => exact ⟨h.1,ih h.2⟩

theorem escaping_split (b : V → Bool) (xs : List V) (start finish : V)
    (hs : xs.head? = some start) (hf : xs.getLast? = some finish)
    (hbs : b start = true) (hbf : b finish = true)
    (hx : ∃ x ∈ xs, b x = false) :
    ∃ p u mid v s, xs = (p ++ [u]) ++ mid ++ v :: s ∧
      (∀ t ∈ p ++ [u], b t = true) ∧ (∀ t ∈ v :: s, b t = true) ∧
      (∃ x y, mid.head? = some x ∧ mid.getLast? = some y ∧ b x = false ∧ b y = false) := by
  obtain ⟨a,x,t,he,ha,hx⟩ := first_bad b xs hx
  have ha0 : a ≠ [] := by
    intro hn
    simp [he,hn] at hs
    subst start
    simp [hbs] at hx
  have hr : ∃ z ∈ (x :: t).reverse, b z = false := by
    exact ⟨x, List.mem_reverse.mpr (by simp), hx⟩
  obtain ⟨q,y,rr,he2,hq,hy⟩ := first_bad b (x :: t).reverse hr
  have hrh : (x :: t).reverse.head? = some finish := by
    rw [List.head?_reverse]
    rw [he] at hf
    simpa using hf
  have hq0 : q ≠ [] := by
    intro hn
    simp [he2,hn] at hrh
    subst finish
    simp [hbf] at hy
  let u := a.getLast ha0
  let v := q.getLast hq0
  have ah : a.dropLast ++ [u] = a := List.dropLast_append_getLast ha0
  have qh : q.dropLast ++ [v] = q := List.dropLast_append_getLast hq0
  have rt : x :: t = (rr.reverse ++ [y]) ++ v :: q.dropLast.reverse := by
    have h := congrArg List.reverse he2
    rw [← qh] at h
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using h
  refine ⟨a.dropLast,u,rr.reverse ++ [y],v,q.dropLast.reverse,?_,?_,?_,?_⟩
  · simp only [ah,he,rt,List.append_assoc]
  · simpa only [ah] using ha
  · intro z hz
    apply hq
    rw [← qh]
    simpa [List.reverse_append, List.mem_reverse] using (List.mem_reverse.mpr hz :
       z ∈ (v :: q.dropLast.reverse).reverse)
  · refine ⟨x,y,?_,by simp,hx,hy⟩
    have hh := congrArg List.head? rt
    cases hrr : rr.reverse <;> simpa [hrr] using hh.symm

-- Cost on interior vertices pays for the increase between boundary potentials.
theorem interior_charge (R : V → V → Prop) (w P Q : V → Nat)
    (pay : ∀ u v, R u v → P v ≤ P u + 2*w v)
    (enter : ∀ u v, R u v → Q v ≤ P u)
    (u v : V) (m : List V) (hc : chain R (u :: m ++ [v])) :
    Q v ≤ P u + 2 * cost w m := by
  induction m generalizing u with
  | nil =>
    have h := enter u v hc.1
    simpa [cost] using h
  | cons x xs ih =>
    have h1 := pay u x hc.1
    have h2 := ih x hc.2
    simp only [cost,List.map_cons,List.sum_cons] at *
    omega

-- Both prefix and suffix costs are certified inside the corridor. The portal
-- test uses all possible first exits and last reentries, not just the chosen path.
theorem chain_endpoints (R S : V → V → Prop)
    (step : ∀ u v, R u v → S u v) (trans : ∀ a b c, S a b → S b c → S a c)
    (u v : V) (m : List V) (h : chain R (u :: m ++ [v])) : S u v := by
  induction m generalizing u with
  | nil => exact step _ _ h.1
  | cons x xs ih => exact trans _ _ _ (step _ _ h.1) (ih x h.2)

theorem reject_escape (R S : V → V → Prop)
    (step : ∀ u v, R u v → S u v) (trans : ∀ a b c, S a b → S b c → S a c) (b : V → Bool) (w P Q F G : V → Nat)
    (pay : ∀ u v, R u v → P v ≤ P u + 2*w v)
    (enter : ∀ u v, R u v → Q v ≤ P u)
    (lowerF : ∀ p u x, chain R (p ++ [u,x]) →
       (∀ z ∈ p ++ [u], b z = true) → b x = false → F u ≤ cost w (p ++ [u]))
    (lowerG : ∀ y v s, chain R (y::v::s) →
       (∀ z ∈ v::s, b z = true) → b y = false → G v ≤ cost w (v::s))
    (portal : ∀ u v x y, R u x → R y v → b u = true → b v = true →
       b x = false → b y = false → S u v → 2*limit + P u < 2*F u + 2*G v + Q v)
    (xs : List V) (start finish : V) (hs : xs.head? = some start)
    (hf : xs.getLast? = some finish) (hb1 : b start = true) (hb2 : b finish = true)
    (hc : chain R xs) (hx : ∃ x ∈ xs, b x = false) :
    limit < cost w xs := by
  obtain ⟨p,u,mid,v,s,he,hp,hq,x,y,hx,hy,hbx,hby⟩ :=
    escaping_split b xs start finish hs hf hb1 hb2 hx
  have hc0 := he ▸ hc
  have hm1 : chain R (u :: mid ++ v :: s) := by
    apply chain_drop_prefix R p
    simpa [List.append_assoc] using hc0
  have hb := interior_charge R w P Q pay enter u v mid (chain_to_last R mid s u v hm1)
  have hfchain : chain R (p ++ [u,x]) := by
    cases h : mid with
    | nil => simp [h] at hx
    | cons a t =>
      have h' : a = x := by simpa [h] using hx
      subst a
      apply chain_prefix R (p ++ [u,x]) (t ++ v::s)
      simpa [h,List.append_assoc] using hc0
  have hyc : mid.dropLast ++ [y] = mid :=
    List.dropLast_append_getLast? y (by simp [hy])
  have hgchain : chain R (y::v::s) := by
    apply chain_drop_prefix R ((p ++ [u]) ++ mid.dropLast)
    have eq : ((p ++ [u]) ++ mid.dropLast) ++ y :: v :: s =
        (p ++ [u]) ++ mid ++ v :: s := by
      calc
        _ = ((p ++ [u]) ++ (mid.dropLast ++ [y])) ++ v :: s := by
          simp [List.append_assoc]
        _ = _ := by rw [hyc]
    exact eq.symm ▸ hc0
  have hux := chain_drop_prefix R p [u,x] hfchain
  have huv := portal u v x y hux.1 hgchain.1
    (hp u (by simp)) (hq v (by simp)) hbx hby
    (chain_endpoints R S step trans u v mid (chain_to_last R mid s u v hm1))
  have hfl := lowerF p u x hfchain hp hbx
  have hgl := lowerG y v s hgchain hq hby
  rw [he, cost_append, cost_append]
  omega

abbrev Point := Nat × Nat

def Step (u v : Point) : Prop :=
  u.1 ≤ v.1 ∧ v.1 ≤ u.1+1 ∧ u.2 ≤ v.2 ∧ v.2 ≤ u.2+1

def Order (u v : Point) : Prop := u.1 ≤ v.1 ∧ u.2 ≤ v.2

def inclusive (r c : Nat → Nat) (a : Point) : Nat := r (a.1+1) + c (a.2+1)
def exclusive (r c : Nat → Nat) (a : Point) : Nat := r a.1 + c a.2

theorem grid_pay (r c : Nat → Nat) (w : Point → Nat)
    (row : ∀ a : Point, r (a.1+1) ≤ r a.1 + w a)
    (col : ∀ a : Point, c (a.2+1) ≤ c a.2 + w a)
    (u v : Point) (h : Step u v) :
    inclusive r c v ≤ inclusive r c u + 2*w v := by
  rcases h with ⟨ha,hb,hc,hd⟩
  have rr : r (v.1+1) ≤ r (u.1+1) + w v := by
    by_cases he : v.1 = u.1
    · rw [he]; omega
    · have he' : v.1 = u.1+1 := by omega
      have hz := row v
      rw [← he']
      exact hz
  have cc : c (v.2+1) ≤ c (u.2+1) + w v := by
    by_cases he : v.2 = u.2
    · rw [he]; omega
    · have he' : v.2 = u.2+1 := by omega
      have hz := col v
      rw [← he']
      exact hz
  unfold inclusive
  omega

theorem grid_enter (r c : Nat → Nat) (hr : Monotone r) (hc : Monotone c)
    (u v : Point) (h : Step u v) : exclusive r c v ≤ inclusive r c u := by
  exact Nat.add_le_add (hr h.2.1) (hc h.2.2.2)

-- If the remaining path must increase an admissible potential from P u to
-- P v, its additional cost pays that increase; no minimizer is pruned.
theorem suffix_charge (R : V → V → Prop) (w P : V → Nat)
    (pay : ∀ u v, R u v → P v ≤ P u + w v) (u v : V) (m : List V)
    (hc : chain R (u :: m ++ [v])) :
    P v ≤ P u + cost w (m ++ [v]) := by
  induction m generalizing u with
  | nil => simpa [cost] using pay u v hc.1
  | cons x xs ih =>
    have h1 := pay u x hc.1
    have h2 := ih x hc.2
    simp only [List.cons_append,cost,List.map_cons,List.sum_cons] at *
    omega

theorem safe_prune (prefixScore suffixScore cap pEnd pHere : Nat)
    (lower : pEnd ≤ pHere + suffixScore)
    (reject : cap + pHere < prefixScore + pEnd) :
    cap < prefixScore + suffixScore := by omega

theorem grid_reject_escape (b : Point → Bool) (w F G : Point → Nat)
    (r c : Nat → Nat) (hr : Monotone r) (hc : Monotone c)
    (row : ∀ a : Point, r (a.1+1) ≤ r a.1 + w a)
    (col : ∀ a : Point, c (a.2+1) ≤ c a.2 + w a)
    (lowerF : ∀ p u x, chain Step (p ++ [u,x]) →
       (∀ z ∈ p ++ [u], b z = true) → b x = false → F u ≤ cost w (p ++ [u]))
    (lowerG : ∀ y v s, chain Step (y::v::s) →
       (∀ z ∈ v::s, b z = true) → b y = false → G v ≤ cost w (v::s))
    (portal : ∀ u v x y, Step u x → Step y v → b u = true → b v = true →
       b x = false → b y = false → Order u v →
       2*limit + inclusive r c u < 2*F u + 2*G v + exclusive r c v)
    (xs : List Point) (start finish : Point) (hs : xs.head? = some start)
    (hf : xs.getLast? = some finish) (hb1 : b start = true) (hb2 : b finish = true)
    (hchain : chain Step xs) (hx : ∃ x ∈ xs, b x = false) :
    limit < cost w xs := by
  exact reject_escape Step Order (fun _ _ h => ⟨h.1,h.2.2.1⟩)
    (fun _ _ _ h j => ⟨le_trans h.1 j.1,le_trans h.2 j.2⟩)
    b w (inclusive r c) (exclusive r c) F G
    (grid_pay r c w row col) (grid_enter r c hr hc) lowerF lowerG portal
    xs start finish hs hf hb1 hb2 hchain hx

#print axioms grid_reject_escape
def pack4 (a b c d : Nat) := a + 4*b + 16*c + 64*d

theorem pack4_decode (a b c d : Nat) (ha : a<4) (hb : b<4) (hc : c<4) (hd : d<4) :
    let p := pack4 a b c d
    p < 256 ∧ p % 4 = a ∧ p / 4 % 4 = b ∧ p / 16 % 4 = c ∧ p / 64 % 4 = d := by
  simp only [pack4]
  omega

#print axioms pack4_decode
#print axioms suffix_charge
#print axioms safe_prune

#print axioms grid_pay
#print axioms grid_enter
#print axioms escaping_split
#print axioms interior_charge
#print axioms reject_escape
end Escape
