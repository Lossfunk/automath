import ExactTripleSetup
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace ExactTriple
open TriangleCertified
theorem check35 : coreCheck board compressedFast 35=true := by decide +kernel
theorem check36 : coreCheck board compressedFast 36=true := by decide +kernel
theorem check37 : coreCheck board compressedFast 37=true := by decide +kernel
theorem check38 : coreCheck board compressedFast 38=true := by decide +kernel
theorem check39 : coreCheck board compressedFast 39=true := by decide +kernel
theorem check40 : coreCheck board compressedFast 40=true := by decide +kernel
theorem check41 : coreCheck board compressedFast 41=true := by decide +kernel
end ExactTriple
