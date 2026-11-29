import GapEightCyclic5
namespace Unshardable.GapEightFour
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem arc13 : anchorCheck 13 = true := by decide +kernel
#print axioms arc13
end Unshardable.GapEightFour
