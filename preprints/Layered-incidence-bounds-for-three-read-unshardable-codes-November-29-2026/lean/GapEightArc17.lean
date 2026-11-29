import GapEightCyclic5
namespace Unshardable.GapEightFour
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem arc17 : anchorCheck 17 = true := by decide +kernel
#print axioms arc17
end Unshardable.GapEightFour
