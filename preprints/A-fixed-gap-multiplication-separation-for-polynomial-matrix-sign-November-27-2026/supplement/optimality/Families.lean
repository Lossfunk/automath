import Family611
import Family710
import Family89
import Family79
import Family88
import Mathlib.Tactic.IntervalCases

open Polynomial
namespace MatrixSign.Optimality
noncomputable section

theorem ordered_families_bound {p : RP} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (he : Endpoints p a b) (hd : p.natDegree ≤ 16) (hp : p.coeff 16 = 1) (hn : NormalForm p) :
    a*b ≤ 60 := by
  have hs := endpoint_degree ha hb he
  have ha8 : a ≤ 8 := by omega
  have hb16 : b ≤ 16 := by omega
  by_contra! hh
  have hc : (a=6 ∧ b=11) ∨ (a=7 ∧ b=10) ∨ (a=8 ∧ b=9) ∨ (a=7 ∧ b=9) ∨ (a=8 ∧ b=8) := by
    interval_cases a <;> simp_all <;> omega
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no_6_11 he hd hp hn
  · exact no_7_10 he hd hp hn
  · exact no_8_9 he hd hp hn
  · exact no_7_9 he hd hp hn
  · exact no_8_8 he hd hp hn

#print axioms ordered_families_bound
end
end MatrixSign.Optimality
