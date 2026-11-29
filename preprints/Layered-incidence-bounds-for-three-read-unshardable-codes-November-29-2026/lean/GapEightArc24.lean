import GapEightArcSplit
namespace Unshardable.GapEightFour
namespace Arc24
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem suffix24 : suffixCheck ([] : List (Fin 24)) = true := by decide
theorem front23 : frontCheck (23 : Fin 24) [] = true := by decide +kernel
theorem suffix23 : suffixCheck ([23] : List (Fin 24)) = true := suffix_cons suffix24 front23
theorem front22 : frontCheck (22 : Fin 24) [23] = true := by decide +kernel
theorem suffix22 : suffixCheck ([22, 23] : List (Fin 24)) = true := suffix_cons suffix23 front22
theorem front21 : frontCheck (21 : Fin 24) [22, 23] = true := by decide +kernel
theorem suffix21 : suffixCheck ([21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix22 front21
theorem front20 : frontCheck (20 : Fin 24) [21, 22, 23] = true := by decide +kernel
theorem suffix20 : suffixCheck ([20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix21 front20
theorem front19 : frontCheck (19 : Fin 24) [20, 21, 22, 23] = true := by decide +kernel
theorem suffix19 : suffixCheck ([19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix20 front19
theorem front18 : frontCheck (18 : Fin 24) [19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix18 : suffixCheck ([18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix19 front18
theorem front17 : frontCheck (17 : Fin 24) [18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix17 : suffixCheck ([17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix18 front17
theorem front16 : frontCheck (16 : Fin 24) [17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix16 : suffixCheck ([16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix17 front16
theorem front15 : frontCheck (15 : Fin 24) [16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix15 : suffixCheck ([15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix16 front15
theorem front14 : frontCheck (14 : Fin 24) [15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix14 : suffixCheck ([14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix15 front14
theorem front13 : frontCheck (13 : Fin 24) [14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix13 : suffixCheck ([13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix14 front13
theorem front12 : frontCheck (12 : Fin 24) [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix12 : suffixCheck ([12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix13 front12
theorem front11 : frontCheck (11 : Fin 24) [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix11 : suffixCheck ([11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix12 front11
theorem front10 : frontCheck (10 : Fin 24) [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix10 : suffixCheck ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix11 front10
theorem front9 : frontCheck (9 : Fin 24) [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix9 : suffixCheck ([9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix10 front9
theorem front8 : frontCheck (8 : Fin 24) [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix8 : suffixCheck ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix9 front8
theorem front7 : frontCheck (7 : Fin 24) [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix7 : suffixCheck ([7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix8 front7
theorem front6 : frontCheck (6 : Fin 24) [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix6 : suffixCheck ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix7 front6
theorem front5 : frontCheck (5 : Fin 24) [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix5 : suffixCheck ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix6 front5
theorem front4 : frontCheck (4 : Fin 24) [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix4 : suffixCheck ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix5 front4
theorem front3 : frontCheck (3 : Fin 24) [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix3 : suffixCheck ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix4 front3
theorem front2 : frontCheck (2 : Fin 24) [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix2 : suffixCheck ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix3 front2
theorem front1 : frontCheck (1 : Fin 24) [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel
theorem suffix1 : suffixCheck ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) = true := suffix_cons suffix2 front1
end Arc24
theorem arc24 : anchorCheck 24 = true := by
  exact Arc24.suffix1
#print axioms arc24
end Unshardable.GapEightFour
