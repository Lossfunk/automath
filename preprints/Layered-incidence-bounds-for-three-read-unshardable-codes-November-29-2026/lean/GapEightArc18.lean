import GapEightCyclic5
namespace Unshardable.GapEightFour
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem arc18 : anchorCheck 18 = true := by decide +kernel
#print axioms arc18
end Unshardable.GapEightFour
