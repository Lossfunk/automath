import ExactTripleSetup
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace ExactTriple
open TriangleCertified
theorem check28 : coreCheck board compressedFast 28=true := by decide +kernel
theorem check29 : coreCheck board compressedFast 29=true := by decide +kernel
theorem check30 : coreCheck board compressedFast 30=true := by decide +kernel
theorem check31 : coreCheck board compressedFast 31=true := by decide +kernel
theorem check32 : coreCheck board compressedFast 32=true := by decide +kernel
theorem check33 : coreCheck board compressedFast 33=true := by decide +kernel
theorem check34 : coreCheck board compressedFast 34=true := by decide +kernel
end ExactTriple
