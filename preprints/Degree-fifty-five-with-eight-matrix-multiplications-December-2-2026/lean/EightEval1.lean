import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row4 : evalRow 4 = values[4]?.getD #[] := by decide +kernel
theorem row5 : evalRow 5 = values[5]?.getD #[] := by decide +kernel
theorem row6 : evalRow 6 = values[6]?.getD #[] := by decide +kernel
theorem row7 : evalRow 7 = values[7]?.getD #[] := by decide +kernel
end Coverage.Eight
