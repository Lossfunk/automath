import GapEightCyclic5
namespace Unshardable.GapEightFour
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem arc15 : anchorCheck 15 = true := by decide +kernel
#print axioms arc15
end Unshardable.GapEightFour
