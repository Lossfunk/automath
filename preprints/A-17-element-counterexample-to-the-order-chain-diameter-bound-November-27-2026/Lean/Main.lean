import Lower
import TreesCheck
import CoverCheck
import PathCheck0
import PathCheck1
import PathCheck2
import PathCheck3
import PathCheck4
import PathCheck5
import PathCheck6
import PathCheck7
import PathCheck8
import PathCheck9
import PathCheck10
import PathCheck11
import PathCheck12
import PathCheck13
import PathCheck14
import PathCheck15
import PathCheck16
namespace StanleyGraph
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem provedPaths : ∀ k<17, ∀ i<limit, pathOk (rowAt k) i=true := by
  intro k hk
  interval_cases k
  · exact checkedPath0
  · exact checkedPath1
  · exact checkedPath2
  · exact checkedPath3
  · exact checkedPath4
  · exact checkedPath5
  · exact checkedPath6
  · exact checkedPath7
  · exact checkedPath8
  · exact checkedPath9
  · exact checkedPath10
  · exact checkedPath11
  · exact checkedPath12
  · exact checkedPath13
  · exact checkedPath14
  · exact checkedPath15
  · exact checkedPath16
theorem provedBalls : ∀ k<17, ∀ b≤5, getB (rowAt k) b=ball (rowAt k) b := by
  intro k hk
  interval_cases k
  · exact checkedBalls0
  · exact checkedBalls1
  · exact checkedBalls2
  · exact checkedBalls3
  · exact checkedBalls4
  · exact checkedBalls5
  · exact checkedBalls6
  · exact checkedBalls7
  · exact checkedBalls8
  · exact checkedBalls9
  · exact checkedBalls10
  · exact checkedBalls11
  · exact checkedBalls12
  · exact checkedBalls13
  · exact checkedBalls14
  · exact checkedBalls15
  · exact checkedBalls16

theorem chain_upper {A B : Set Band} (hA : anti A) (hB : anti B) :
    ∃ n≤5, Walk chainEdge n A B :=
  exact_cover_sound rowAt provedPaths checkedTrees provedBalls
    (fun i hi => beq_iff_eq.mp (checkedCover i hi)) hA hB

/-- A connected 17-element poset separating the diameters by at least two. -/
theorem counterexample17 :
    Fintype.card Band=17 ∧ connected Set.univ ∧
      (∃ I J : Set Band, ideal I ∧ ideal J ∧
        ∀ n, Walk orderEdge n I J → 7≤n) ∧
      (∀ A B : Set Band, anti A → anti B → ∃ n≤5, Walk chainEdge n A B) :=
  ⟨band_card,band_connected,⟨setOf oddLow,setOf evenLow,odd_ideal,even_ideal,
     fun _ => order_lower⟩,fun _ _ => chain_upper⟩

#print axioms counterexample17

end StanleyGraph
