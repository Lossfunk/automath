import ExactFullSetup
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace ExactFull
open TriangleCertified
theorem check63 : coreCheck board compressedFast 63=true := by decide +kernel
theorem check64 : coreCheck board compressedFast 64=true := by decide +kernel
theorem check65 : coreCheck board compressedFast 65=true := by decide +kernel
theorem check66 : coreCheck board compressedFast 66=true := by decide +kernel
theorem check67 : coreCheck board compressedFast 67=true := by decide +kernel
theorem check68 : coreCheck board compressedFast 68=true := by decide +kernel
theorem check69 : coreCheck board compressedFast 69=true := by decide +kernel
end ExactFull
