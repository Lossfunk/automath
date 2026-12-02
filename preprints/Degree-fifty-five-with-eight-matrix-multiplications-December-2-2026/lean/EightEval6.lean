import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row24 : evalRow 24 = values[24]?.getD #[] := by decide +kernel
theorem row25 : evalRow 25 = values[25]?.getD #[] := by decide +kernel
theorem row26 : evalRow 26 = values[26]?.getD #[] := by decide +kernel
theorem row27 : evalRow 27 = values[27]?.getD #[] := by decide +kernel
end Coverage.Eight
