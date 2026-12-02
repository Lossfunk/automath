import EightEvalData
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem row16 : evalRow 16 = values[16]?.getD #[] := by decide +kernel
theorem row17 : evalRow 17 = values[17]?.getD #[] := by decide +kernel
theorem row18 : evalRow 18 = values[18]?.getD #[] := by decide +kernel
theorem row19 : evalRow 19 = values[19]?.getD #[] := by decide +kernel
end Coverage.Eight
