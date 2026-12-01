import ExactFullSetup
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace ExactFull
open TriangleCertified
theorem check42 : coreCheck board compressedFast 42=true := by decide +kernel
theorem check43 : coreCheck board compressedFast 43=true := by decide +kernel
theorem check44 : coreCheck board compressedFast 44=true := by decide +kernel
theorem check45 : coreCheck board compressedFast 45=true := by decide +kernel
theorem check46 : coreCheck board compressedFast 46=true := by decide +kernel
theorem check47 : coreCheck board compressedFast 47=true := by decide +kernel
theorem check48 : coreCheck board compressedFast 48=true := by decide +kernel
end ExactFull
