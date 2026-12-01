import ExactFullSetup
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace ExactFull
open TriangleCertified
theorem check49 : coreCheck board compressedFast 49=true := by decide +kernel
theorem check50 : coreCheck board compressedFast 50=true := by decide +kernel
theorem check51 : coreCheck board compressedFast 51=true := by decide +kernel
theorem check52 : coreCheck board compressedFast 52=true := by decide +kernel
theorem check53 : coreCheck board compressedFast 53=true := by decide +kernel
theorem check54 : coreCheck board compressedFast 54=true := by decide +kernel
theorem check55 : coreCheck board compressedFast 55=true := by decide +kernel
end ExactFull
