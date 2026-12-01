import ExactTripleSetup
set_option maxRecDepth 60000
set_option maxHeartbeats 0
namespace ExactTriple
open TriangleCertified
theorem check7 : coreCheck board compressedFast 7=true := by decide +kernel
theorem check8 : coreCheck board compressedFast 8=true := by decide +kernel
theorem check9 : coreCheck board compressedFast 9=true := by decide +kernel
theorem check10 : coreCheck board compressedFast 10=true := by decide +kernel
theorem check11 : coreCheck board compressedFast 11=true := by decide +kernel
theorem check12 : coreCheck board compressedFast 12=true := by decide +kernel
theorem check13 : coreCheck board compressedFast 13=true := by decide +kernel
end ExactTriple
