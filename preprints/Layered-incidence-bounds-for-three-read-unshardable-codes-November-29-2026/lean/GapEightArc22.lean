import GapEightArcSplit
namespace Unshardable.GapEightFour
namespace Arc22
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem suffix22 : suffixCheck ([] : List (Fin 22)) = true := by decide
theorem front21 : frontCheck (21 : Fin 22) [] = true := by decide +kernel
theorem suffix21 : suffixCheck ([21] : List (Fin 22)) = true := suffix_cons suffix22 front21
theorem front20 : frontCheck (20 : Fin 22) [21] = true := by decide +kernel
theorem suffix20 : suffixCheck ([20, 21] : List (Fin 22)) = true := suffix_cons suffix21 front20
theorem front19 : frontCheck (19 : Fin 22) [20, 21] = true := by decide +kernel
theorem suffix19 : suffixCheck ([19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix20 front19
theorem front18 : frontCheck (18 : Fin 22) [19, 20, 21] = true := by decide +kernel
theorem suffix18 : suffixCheck ([18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix19 front18
theorem front17 : frontCheck (17 : Fin 22) [18, 19, 20, 21] = true := by decide +kernel
theorem suffix17 : suffixCheck ([17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix18 front17
theorem front16 : frontCheck (16 : Fin 22) [17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix16 : suffixCheck ([16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix17 front16
theorem front15 : frontCheck (15 : Fin 22) [16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix15 : suffixCheck ([15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix16 front15
theorem front14 : frontCheck (14 : Fin 22) [15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix14 : suffixCheck ([14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix15 front14
theorem front13 : frontCheck (13 : Fin 22) [14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix13 : suffixCheck ([13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix14 front13
theorem front12 : frontCheck (12 : Fin 22) [13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix12 : suffixCheck ([12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix13 front12
theorem front11 : frontCheck (11 : Fin 22) [12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix11 : suffixCheck ([11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix12 front11
theorem front10 : frontCheck (10 : Fin 22) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix10 : suffixCheck ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix11 front10
theorem front9 : frontCheck (9 : Fin 22) [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix9 : suffixCheck ([9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix10 front9
theorem front8 : frontCheck (8 : Fin 22) [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix8 : suffixCheck ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix9 front8
theorem front7 : frontCheck (7 : Fin 22) [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix7 : suffixCheck ([7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix8 front7
theorem front6 : frontCheck (6 : Fin 22) [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix6 : suffixCheck ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix7 front6
theorem front5 : frontCheck (5 : Fin 22) [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix5 : suffixCheck ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix6 front5
theorem front4 : frontCheck (4 : Fin 22) [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix4 : suffixCheck ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix5 front4
theorem front3 : frontCheck (3 : Fin 22) [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix3 : suffixCheck ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix4 front3
theorem front2 : frontCheck (2 : Fin 22) [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix2 : suffixCheck ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix3 front2
theorem front1 : frontCheck (1 : Fin 22) [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel
theorem suffix1 : suffixCheck ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List (Fin 22)) = true := suffix_cons suffix2 front1
end Arc22
theorem arc22 : anchorCheck 22 = true := by
  exact Arc22.suffix1
#print axioms arc22
end Unshardable.GapEightFour
