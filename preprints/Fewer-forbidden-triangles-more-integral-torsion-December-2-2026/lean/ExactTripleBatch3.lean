import ExactTripleSetup
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace ExactTriple
open TriangleCertified
theorem check21 : coreCheck board compressedFast 21=true := by decide +kernel
theorem check22 : coreCheck board compressedFast 22=true := by decide +kernel
theorem check23 : coreCheck board compressedFast 23=true := by decide +kernel
theorem check24 : coreCheck board compressedFast 24=true := by decide +kernel
theorem check25 : coreCheck board compressedFast 25=true := by decide +kernel
theorem check26 : coreCheck board compressedFast 26=true := by decide +kernel
theorem check27 : coreCheck board compressedFast 27=true := by decide +kernel
end ExactTriple
