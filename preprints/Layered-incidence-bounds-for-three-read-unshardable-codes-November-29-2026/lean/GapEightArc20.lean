import GapEightCyclic5
namespace Unshardable.GapEightFour
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem arc20 : anchorCheck 20 = true := by decide +kernel
#print axioms arc20
end Unshardable.GapEightFour
