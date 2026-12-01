import ExactTripleSetup
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace ExactTriple
open TriangleCertified
theorem check14 : coreCheck board compressedFast 14=true := by decide +kernel
theorem check15 : coreCheck board compressedFast 15=true := by decide +kernel
theorem check16 : coreCheck board compressedFast 16=true := by decide +kernel
theorem check17 : coreCheck board compressedFast 17=true := by decide +kernel
theorem check18 : coreCheck board compressedFast 18=true := by decide +kernel
theorem check19 : coreCheck board compressedFast 19=true := by decide +kernel
theorem check20 : coreCheck board compressedFast 20=true := by decide +kernel
end ExactTriple
