import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row8 : evalRow 8 = values[8]?.getD #[] := by decide +kernel
theorem row9 : evalRow 9 = values[9]?.getD #[] := by decide +kernel
theorem row10 : evalRow 10 = values[10]?.getD #[] := by decide +kernel
theorem row11 : evalRow 11 = values[11]?.getD #[] := by decide +kernel
end Coverage.Eight
