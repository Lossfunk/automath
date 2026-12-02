import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row12 : evalRow 12 = values[12]?.getD #[] := by decide +kernel
theorem row13 : evalRow 13 = values[13]?.getD #[] := by decide +kernel
theorem row14 : evalRow 14 = values[14]?.getD #[] := by decide +kernel
theorem row15 : evalRow 15 = values[15]?.getD #[] := by decide +kernel
end Coverage.Eight
