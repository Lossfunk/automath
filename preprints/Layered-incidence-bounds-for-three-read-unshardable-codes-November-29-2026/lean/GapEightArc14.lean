import GapEightCyclic5
namespace Unshardable.GapEightFour
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem arc14 : anchorCheck 14 = true := by decide +kernel
#print axioms arc14
end Unshardable.GapEightFour
