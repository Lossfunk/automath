import GapEightCyclic5
namespace Unshardable.GapEightFour
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem arc21 : anchorCheck 21 = true := by decide +kernel
#print axioms arc21
end Unshardable.GapEightFour
