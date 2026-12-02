import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row0 : evalRow 0 = values[0]?.getD #[] := by decide +kernel
theorem row1 : evalRow 1 = values[1]?.getD #[] := by decide +kernel
theorem row2 : evalRow 2 = values[2]?.getD #[] := by decide +kernel
theorem row3 : evalRow 3 = values[3]?.getD #[] := by decide +kernel
end Coverage.Eight
