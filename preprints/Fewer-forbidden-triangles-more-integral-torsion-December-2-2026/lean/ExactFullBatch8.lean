import ExactFullSetup
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace ExactFull
open TriangleCertified
theorem check56 : coreCheck board compressedFast 56=true := by decide +kernel
theorem check57 : coreCheck board compressedFast 57=true := by decide +kernel
theorem check58 : coreCheck board compressedFast 58=true := by decide +kernel
theorem check59 : coreCheck board compressedFast 59=true := by decide +kernel
theorem check60 : coreCheck board compressedFast 60=true := by decide +kernel
theorem check61 : coreCheck board compressedFast 61=true := by decide +kernel
theorem check62 : coreCheck board compressedFast 62=true := by decide +kernel
end ExactFull
