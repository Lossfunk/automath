import GapEightCyclic5
namespace Unshardable.GapEightFour
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem arc16 : anchorCheck 16 = true := by decide +kernel
#print axioms arc16
end Unshardable.GapEightFour
