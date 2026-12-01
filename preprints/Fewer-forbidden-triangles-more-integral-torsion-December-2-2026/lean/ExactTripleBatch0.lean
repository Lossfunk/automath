import ExactTripleSetup
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace ExactTriple
open TriangleCertified
theorem check0 : coreCheck board compressedFast 0=true := by decide +kernel
theorem check1 : coreCheck board compressedFast 1=true := by decide +kernel
theorem check2 : coreCheck board compressedFast 2=true := by decide +kernel
theorem check3 : coreCheck board compressedFast 3=true := by decide +kernel
theorem check4 : coreCheck board compressedFast 4=true := by decide +kernel
theorem check5 : coreCheck board compressedFast 5=true := by decide +kernel
theorem check6 : coreCheck board compressedFast 6=true := by decide +kernel
end ExactTriple
